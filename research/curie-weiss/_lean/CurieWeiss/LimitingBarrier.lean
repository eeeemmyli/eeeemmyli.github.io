module

public import CurieWeiss.BarrierProfile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Uniform leading limiting-barrier expansion sufficient for the three regimes.

This proves |D_infinity-3*delta^5/40| <= 42*delta^6 for the actual well,
on the original delta domain. It does not claim the sharper two-term Q12
expansion or any jump/diffusion MFPT error bound.

Strategy: integrate the signed density bound, evaluate the cubic polynomial
primitive exactly, and control its actual-root endpoint defect by an exact
factorization and the already proved root bounds. All constants are explicit.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

noncomputable section

def barrierPolynomial (δ u : ℝ) : ℝ :=
  δ ^ 3 * u ^ 2 / 12 - δ ^ 2 * u ^ 3 / 18 + δ * u ^ 4 / 72 - u ^ 5 / 810

theorem integral_physical_cubic (δ s : ℝ) :
    (∫ x in (0 : ℝ)..s, physicalCubicProfile δ x ^ 3 / 3) = barrierPolynomial δ (s ^ 2) := by
  let P : ℝ → ℝ := fun x => δ ^ 3 * x ^ 4 / 12 - δ ^ 2 * x ^ 6 / 18 +
    δ * x ^ 8 / 72 - x ^ 10 / 810
  have hd (x : ℝ) : HasDerivAt P (physicalCubicProfile δ x ^ 3 / 3) x := by
    have d4 := (((hasDerivAt_id x).pow 4).const_mul (δ ^ 3)).div_const 12
    have d6 := (((hasDerivAt_id x).pow 6).const_mul (δ ^ 2)).div_const 18
    have d8 := (((hasDerivAt_id x).pow 8).const_mul δ).div_const 72
    have d10 := ((hasDerivAt_id x).pow 10).div_const 810
    convert ((d4.sub d6).add d8).sub d10 using 1
    · funext y
      simp only [P, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, physicalCubicProfile]
      ring
  have hc : Continuous (fun x => physicalCubicProfile δ x ^ 3 / 3) := by
    unfold physicalCubicProfile
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable 0 s)]
  dsimp [P, barrierPolynomial]
  ring

theorem barrierPolynomial_defect (δ u : ℝ) :
    (3 / 40 : ℝ) * δ ^ 5 - barrierPolynomial δ u =
      (3 * δ - u) ^ 4 * (4 * u + 3 * δ) / 3240 := by
  unfold barrierPolynomial
  ring

theorem barrierPolynomial_root_defect (δ s : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) :
    0 ≤ (3 / 40 : ℝ) * δ ^ 5 - barrierPolynomial δ (s ^ 2) ∧
      (3 / 40 : ℝ) * δ ^ 5 - barrierPolynomial δ (s ^ 2) ≤ 31 * δ ^ 6 := by
  obtain ⟨hl, hu⟩ := curieWeiss_root_bounds δ s hδ hs hroot
  have hv0 : 0 ≤ 3 * δ - s ^ 2 := sub_nonneg.mpr hu
  have hv : 3 * δ - s ^ 2 ≤ 9 * δ ^ 2 := by
    have hc := (div_le_iff₀ (by linarith : 0 < 1 + 3 * δ)).mp hl
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * δ) (sub_nonneg.mpr hu)]
  have hpow := pow_le_pow_left₀ hv0 hv 4
  have hf : 4 * s ^ 2 + 3 * δ ≤ 15 * δ := by linarith only [hu]
  have hf0 : 0 ≤ 4 * s ^ 2 + 3 * δ := by positivity
  have hδ3 : δ ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hδ.le (by linarith : δ ≤ 1) 3
  have hδ9 : δ ^ 9 ≤ δ ^ 6 := by
    calc
      δ ^ 9 = δ ^ 6 * δ ^ 3 := by ring
      _ ≤ δ ^ 6 * 1 := mul_le_mul_of_nonneg_left hδ3 (pow_nonneg hδ.le 6)
      _ = δ ^ 6 := mul_one _
  rw [barrierPolynomial_defect]
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hv0 4) hf0) (by norm_num)
  · calc
      _ ≤ (9 * δ ^ 2) ^ 4 * (15 * δ) / 3240 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hpow hf hf0 (pow_nonneg (by positivity) 4)) (by norm_num)
      _ = (243 / 8 : ℝ) * δ ^ 9 := by ring
      _ ≤ 31 * δ ^ 9 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hδ.le 9)
      _ ≤ 31 * δ ^ 6 := mul_le_mul_of_nonneg_left hδ9 (by norm_num)

theorem limitingBarrier_cubic_error (δ s : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) :
    0 ≤ barrierPolynomial δ (s ^ 2) - limitingBarrierDifference (1 + δ) s ∧
      barrierPolynomial δ (s ^ 2) - limitingBarrierDifference (1 + δ) s ≤ 11 * δ ^ 6 := by
  have hsub : Icc (0 : ℝ) s ⊆ Ioo (-1 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hs.2⟩
  have hf := (continuousOn_thermodynamicSlope (1 + δ)).mono hsub
  have hD : ContinuousOn (limitingBarrierIntegrand (1 + δ)) (Icc (0 : ℝ) s) :=
    hf.neg.sub (continuous_tanh_exact.comp_continuousOn hf.neg)
  have hDI : IntervalIntegrable (limitingBarrierIntegrand (1 + δ)) volume 0 s :=
    hD.intervalIntegrable_of_Icc hs.1.le
  have hP : Continuous (fun x => physicalCubicProfile δ x ^ 3 / 3) := by
    unfold physicalCubicProfile
    fun_prop
  have hPI := hP.intervalIntegrable (μ := volume) 0 s
  let E : ℝ → ℝ := fun x => physicalCubicProfile δ x ^ 3 / 3 - limitingBarrierIntegrand (1 + δ) x
  let B : ℝ → ℝ := fun x => δ ^ 2 * x ^ 7 + (2 / 15 : ℝ) * δ ^ 5 * x ^ 5
  have hEI : IntervalIntegrable E volume 0 s := hPI.sub hDI
  have hBI : IntervalIntegrable B volume 0 s := (by fun_prop : Continuous B).intervalIntegrable 0 s
  have hzero : 0 ≤ ∫ x in (0 : ℝ)..s, E x :=
    intervalIntegral.integral_nonneg hs.1.le
      (fun x hx => (limiting_barrier_density_error δ s x hδ hδ0 hs hroot hx).1)
  have hle : (∫ x in (0 : ℝ)..s, E x) ≤ ∫ x in (0 : ℝ)..s, B x :=
    intervalIntegral.integral_mono_on hs.1.le hEI hBI
      (fun x hx => (limiting_barrier_density_error δ s x hδ hδ0 hs hroot hx).2)
  have hEval : (∫ x in (0 : ℝ)..s, E x) =
      barrierPolynomial δ (s ^ 2) - limitingBarrierDifference (1 + δ) s := by
    exact (intervalIntegral.integral_sub hPI hDI).trans
      (congrArg (fun t => t - limitingBarrierDifference (1 + δ) s) (integral_physical_cubic δ s))
  have hBval : (∫ x in (0 : ℝ)..s, B x) = δ ^ 2 * s ^ 8 / 8 + δ ^ 5 * s ^ 6 / 45 := by
    dsimp [B]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ => δ ^ 2 * x ^ 7)).intervalIntegrable 0 s)
      ((by fun_prop : Continuous (fun x : ℝ => (2 / 15 : ℝ) * δ ^ 5 * x ^ 5)).intervalIntegrable 0 s)]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hu := (curieWeiss_root_bounds δ s hδ hs hroot).2
  have hs8 : s ^ 8 ≤ 81 * δ ^ 4 := by
    convert pow_le_pow_left₀ (sq_nonneg s) hu 4 using 1 <;> ring
  have hs6 : s ^ 6 ≤ 27 * δ ^ 3 := by
    convert pow_le_pow_left₀ (sq_nonneg s) hu 3 using 1 <;> ring
  have hδ2 : δ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hδ.le (by linarith : δ ≤ 1) 2
  have hδ8 : δ ^ 8 ≤ δ ^ 6 := by
    calc
      δ ^ 8 = δ ^ 6 * δ ^ 2 := by ring
      _ ≤ δ ^ 6 * 1 := mul_le_mul_of_nonneg_left hδ2 (pow_nonneg hδ.le 6)
      _ = δ ^ 6 := mul_one _
  have hBbound : δ ^ 2 * s ^ 8 / 8 + δ ^ 5 * s ^ 6 / 45 ≤ 11 * δ ^ 6 := by
    have h8 := mul_le_mul_of_nonneg_left hs8 (pow_nonneg hδ.le 2)
    have h6 := mul_le_mul_of_nonneg_left hs6 (pow_nonneg hδ.le 5)
    nlinarith only [h8, h6, hδ8, pow_nonneg hδ.le 6]
  rw [hEval] at hzero hle
  rw [hBval] at hle
  exact ⟨hzero, le_trans hle hBbound⟩

theorem limitingBarrier_uniform_leading (δ s : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) :
    |limitingBarrierDifference (1 + δ) s - (3 / 40 : ℝ) * δ ^ 5| ≤ 42 * δ ^ 6 := by
  obtain ⟨hP0, hP1⟩ := barrierPolynomial_root_defect δ s hδ hδ0 hs hroot
  obtain ⟨hE0, hE1⟩ := limitingBarrier_cubic_error δ s hδ hδ0 hs hroot
  rw [abs_of_nonpos (by linarith only [hP0, hE0])]
  linarith only [hP1, hE1]

theorem limitingBarrier_positiveWell (δ : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    |limitingBarrierDifference (1 + δ) (positiveWell δ) - (3 / 40 : ℝ) * δ ^ 5| ≤ 42 * δ ^ 6 := by
  obtain ⟨hs, hroot⟩ := positiveWell_spec δ hδ hδ0
  exact limitingBarrier_uniform_leading δ (positiveWell δ) hδ hδ0 hs hroot

end

end CurieWeiss
