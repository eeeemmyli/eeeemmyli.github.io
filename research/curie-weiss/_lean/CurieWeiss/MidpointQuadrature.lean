module

public import CurieWeiss.PolynomialCoefficients
public import Mathlib.Tactic.Linarith

/-!
The L1 midpoint cell estimate required by direct (15).

Intuition: the linear Taylor term integrates to zero about the midpoint.
The remaining Peano kernel is (x-a)^2/2 on the left half and (b-x)^2/2
on the right. Each kernel is bounded by (b-a)^2/8.

Strategy: obtain the exact kernel identity from FTC applied to
((x-p)^2/2)*g'(x)-(x-p)*g(x), separately with p=a and p=b.
Then use absolute-integral bounds and concatenate the two half intervals.

The generic derivative hypotheses must still be instantiated and estimated
for the actual localized Curie-Weiss profiles. This lemma alone does not
prove direct (8) or its uniform Gaussian derivative bounds.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

private theorem second_kernel_integral
    (g dg ddg : ℝ → ℝ) (p u v : ℝ) (huv : u ≤ v)
    (hg : ∀ x ∈ Icc u v, HasDerivAt g (dg x) x)
    (hdg : ∀ x ∈ Icc u v, HasDerivAt dg (ddg x) x)
    (hddg : ContinuousOn ddg (Icc u v)) :
    (∫ x in u..v, ((x - p) ^ 2 / 2) * ddg x) - (∫ x in u..v, g x) =
      ((v - p) ^ 2 / 2 * dg v - (v - p) * g v) -
        ((u - p) ^ 2 / 2 * dg u - (u - p) * g u) := by
  let P : ℝ → ℝ := fun x => ((x - p) ^ 2 / 2) * dg x - (x - p) * g x
  have hd (x : ℝ) (hx : x ∈ Icc u v) :
      HasDerivAt P (((x - p) ^ 2 / 2) * ddg x - g x) x := by
    have hlin := (hasDerivAt_id x).sub_const p
    convert ((((hlin.pow 2).div_const 2).mul (hdg x hx)).sub
      (hlin.mul (hg x hx))) using 1
    · funext y
      simp only [P, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, Pi.pow_apply]
      ring
  have hcG : ContinuousOn g (Icc u v) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hcK : Continuous (fun x : ℝ => (x - p) ^ 2 / 2) := by fun_prop
  have hKI : IntervalIntegrable (fun x => ((x - p) ^ 2 / 2) * ddg x) volume u v :=
    (hcK.continuousOn.mul hddg).intervalIntegrable_of_Icc huv
  have hGI : IntervalIntegrable g volume u v := hcG.intervalIntegrable_of_Icc huv
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x ((uIcc_of_le huv) ▸ hx)) (hKI.sub hGI)
  rw [intervalIntegral.integral_sub hKI hGI] at h
  exact h

theorem midpoint_kernel_identity (g dg ddg : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (dg x) x)
    (hdg : ∀ x ∈ Icc a b, HasDerivAt dg (ddg x) x)
    (hddg : ContinuousOn ddg (Icc a b)) :
    (∫ x in a..b, g x) - (b - a) * g ((a + b) / 2) =
      (∫ x in a..((a + b) / 2), ((x - a) ^ 2 / 2) * ddg x) +
        (∫ x in ((a + b) / 2)..b, ((x - b) ^ 2 / 2) * ddg x) := by
  let c := (a + b) / 2
  have hac : a ≤ c := by dsimp [c]; linarith only [hab]
  have hcb : c ≤ b := by dsimp [c]; linarith only [hab]
  have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  have hright : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  have hl := second_kernel_integral g dg ddg a a c hac
    (fun x hx => hg x (hleft hx)) (fun x hx => hdg x (hleft hx)) (hddg.mono hleft)
  have hr := second_kernel_integral g dg ddg b c b hcb
    (fun x hx => hg x (hright hx)) (fun x hx => hdg x (hright hx)) (hddg.mono hright)
  have hcG : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hs : (∫ x in a..c, g x) + (∫ x in c..b, g x) = ∫ x in a..b, g x :=
    intervalIntegral.integral_add_adjacent_intervals
    ((hcG.mono hleft).intervalIntegrable_of_Icc hac)
    ((hcG.mono hright).intervalIntegrable_of_Icc hcb)
  dsimp [c] at hl hr hs ⊢
  nlinarith only [hl, hr, hs]

private theorem weighted_integral_abs_bound
    (K f : ℝ → ℝ) (u v H : ℝ) (huv : u ≤ v)
    (hK : ContinuousOn K (Icc u v)) (hf : ContinuousOn f (Icc u v))
    (hK0 : ∀ x ∈ Icc u v, 0 ≤ K x) (hKH : ∀ x ∈ Icc u v, K x ≤ H) :
    |∫ x in u..v, K x * f x| ≤ H * (∫ x in u..v, |f x|) := by
  have hAI : IntervalIntegrable (fun x => |K x * f x|) volume u v :=
    (hK.mul hf).abs.intervalIntegrable_of_Icc huv
  have hBI : IntervalIntegrable (fun x => H * |f x|) volume u v :=
    (continuousOn_const.mul hf.abs).intervalIntegrable_of_Icc huv
  calc
    _ ≤ ∫ x in u..v, |K x * f x| := intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ ∫ x in u..v, H * |f x| := intervalIntegral.integral_mono_on huv hAI hBI (by
      intro x hx
      rw [abs_mul, abs_of_nonneg (hK0 x hx)]
      exact mul_le_mul_of_nonneg_right (hKH x hx) (abs_nonneg _))
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem midpoint_error_L1 (g dg ddg : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (dg x) x)
    (hdg : ∀ x ∈ Icc a b, HasDerivAt dg (ddg x) x)
    (hddg : ContinuousOn ddg (Icc a b)) :
    |(∫ x in a..b, g x) - (b - a) * g ((a + b) / 2)| ≤
      ((b - a) ^ 2 / 8) * (∫ x in a..b, |ddg x|) := by
  let c := (a + b) / 2
  let H := (b - a) ^ 2 / 8
  have hac : a ≤ c := by dsimp [c]; linarith only [hab]
  have hcb : c ≤ b := by dsimp [c]; linarith only [hab]
  have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  have hright : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  have hKl : ∀ x ∈ Icc a c, (x - a) ^ 2 / 2 ≤ H := by
    intro x hx
    have hv0 : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hv : x - a ≤ (b - a) / 2 := by dsimp [c] at hx; linarith [hx.2]
    have hsq := pow_le_pow_left₀ hv0 hv 2
    dsimp [H]
    nlinarith only [hsq]
  have hKr : ∀ x ∈ Icc c b, (x - b) ^ 2 / 2 ≤ H := by
    intro x hx
    have hv0 : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hv : b - x ≤ (b - a) / 2 := by dsimp [c] at hx; linarith [hx.1]
    have hsq := pow_le_pow_left₀ hv0 hv 2
    dsimp [H]
    nlinarith only [hsq]
  have hl := weighted_integral_abs_bound (fun x => (x - a) ^ 2 / 2) ddg a c H hac
    (by fun_prop) (hddg.mono hleft)
    (fun x _ => div_nonneg (sq_nonneg _) (by norm_num)) hKl
  have hr := weighted_integral_abs_bound (fun x => (x - b) ^ 2 / 2) ddg c b H hcb
    (by fun_prop) (hddg.mono hright)
    (fun x _ => div_nonneg (sq_nonneg _) (by norm_num)) hKr
  have hs : (∫ x in a..c, |ddg x|) + (∫ x in c..b, |ddg x|) = ∫ x in a..b, |ddg x| :=
    intervalIntegral.integral_add_adjacent_intervals
    ((hddg.abs.mono hleft).intervalIntegrable_of_Icc hac)
    ((hddg.abs.mono hright).intervalIntegrable_of_Icc hcb)
  rw [midpoint_kernel_identity g dg ddg a b hab hg hdg hddg]
  calc
    _ ≤ |∫ x in a..c, ((x - a) ^ 2 / 2) * ddg x| +
        |∫ x in c..b, ((x - b) ^ 2 / 2) * ddg x| := abs_add_le _ _
    _ ≤ H * (∫ x in a..c, |ddg x|) + H * (∫ x in c..b, |ddg x|) := add_le_add hl hr
    _ = H * (∫ x in a..b, |ddg x|) := by rw [← mul_add, hs]

end CurieWeiss
