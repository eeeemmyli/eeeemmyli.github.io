module

public import CurieWeiss.PolynomialCoefficients
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-!
The parameter-free analytic estimates in the first three lines of Q9.

Intuition: the derivative of u-tanh(u) is tanh(u)^2. Successive comparison
with the derivatives of u^3/3 and 2u^5/15 controls the signed remainder.
Strategy: derive the exact tanh derivative, apply monotonicity on [0,infinity),
and separately verify the manuscript's two integral representations by FTC.

Every numerical constant here is explicit. The statements hold for every
u>=0 and contain no N/delta-dependent implicit constant. The final Q9 bound
for D_infinity additionally needs the model-specific profile and root bounds;
that final step is not claimed in this module.
-/

public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

theorem hasDerivAt_tanh_exact (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  convert h using 1
  · funext y
    exact Real.tanh_eq_sinh_div_cosh y
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]

theorem continuous_tanh_exact : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_tanh_exact x).continuousAt)

theorem tanh_nonneg_of_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rw [Real.tanh_eq]
  apply div_nonneg
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  · exact (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).le

private theorem hasDerivAt_sub_tanh (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - Real.tanh y) (Real.tanh x ^ 2) x := by
  convert (hasDerivAt_id x).sub (hasDerivAt_tanh_exact x) using 1
  · funext y
    simp only [Pi.sub_apply, id_eq]
  · ring

theorem sub_tanh_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ u - Real.tanh u := by
  have hm : Monotone (fun x : ℝ => x - Real.tanh x) :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_sub_tanh (fun x => sq_nonneg (Real.tanh x))
  simpa using hm hu

theorem tanh_le_self (u : ℝ) (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  linarith [sub_tanh_nonneg u hu]

theorem sq_sub_tanh_sq_nonneg (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ u ^ 2 - Real.tanh u ^ 2 := by
  have ht := tanh_nonneg_of_nonneg u hu
  have hle := tanh_le_self u hu
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hu ht)]

private theorem hasDerivAt_cubic_gap (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 3 / 3 - (y - Real.tanh y))
      (x ^ 2 - Real.tanh x ^ 2) x := by
  convert (((hasDerivAt_id x).pow 3).div_const 3).sub (hasDerivAt_sub_tanh x) using 1
  · funext y
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    ring

theorem sub_tanh_le_cubic (u : ℝ) (hu : 0 ≤ u) :
    u - Real.tanh u ≤ u ^ 3 / 3 := by
  let H : ℝ → ℝ := fun x => x ^ 3 / 3 - (x - Real.tanh x)
  have hd (x : ℝ) : HasDerivAt H (x ^ 2 - Real.tanh x ^ 2) x := hasDerivAt_cubic_gap x
  have hdiff : Differentiable ℝ H := fun x => (hd x).differentiableAt
  have hm : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    exact sq_sub_tanh_sq_nonneg x (interior_subset hx)
  have hz : H 0 ≤ H u := hm (by simp) hu hu
  have hn : 0 ≤ u ^ 3 / 3 - (u - Real.tanh u) := by simpa [H] using hz
  linarith

theorem sq_sub_tanh_sq_le_quartic (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 - Real.tanh u ^ 2 ≤ (2 / 3 : ℝ) * u ^ 4 := by
  have ht := tanh_nonneg_of_nonneg u hu
  have hsum : u + Real.tanh u ≤ 2 * u := by linarith [tanh_le_self u hu]
  calc
    u ^ 2 - Real.tanh u ^ 2 = (u - Real.tanh u) * (u + Real.tanh u) := by ring
    _ ≤ (u ^ 3 / 3) * (2 * u) :=
      mul_le_mul (sub_tanh_le_cubic u hu) hsum (add_nonneg hu ht)
        (div_nonneg (pow_nonneg hu 3) (by norm_num))
    _ = (2 / 3 : ℝ) * u ^ 4 := by ring

theorem tanh_cubic_remainder_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ u ^ 3 / 3 - (u - Real.tanh u) ∧
      u ^ 3 / 3 - (u - Real.tanh u) ≤ 2 * u ^ 5 / 15 := by
  refine ⟨sub_nonneg.mpr (sub_tanh_le_cubic u hu), ?_⟩
  let P : ℝ → ℝ := fun x => 2 * x ^ 5 / 15 - (x ^ 3 / 3 - (x - Real.tanh x))
  have hd (x : ℝ) : HasDerivAt P ((2 / 3 : ℝ) * x ^ 4 -
      (x ^ 2 - Real.tanh x ^ 2)) x := by
    dsimp only [P]
    convert ((((hasDerivAt_id x).pow 5).mul_const (2 / 15 : ℝ)).sub
      (hasDerivAt_cubic_gap x)) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp only [id_eq]
      ring
  have hdiff : Differentiable ℝ P := fun x => (hd x).differentiableAt
  have hm : MonotoneOn P (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    exact sub_nonneg.mpr (sq_sub_tanh_sq_le_quartic x (interior_subset hx))
  have hz : P 0 ≤ P u := hm (by simp) hu hu
  have hn : 0 ≤ 2 * u ^ 5 / 15 - (u ^ 3 / 3 - (u - Real.tanh u)) := by
    simpa [P] using hz
  linarith

theorem sub_tanh_eq_integral (u : ℝ) :
    u - Real.tanh u = ∫ x in (0 : ℝ)..u, Real.tanh x ^ 2 := by
  have hi : IntervalIntegrable (fun x => Real.tanh x ^ 2) volume 0 u :=
    (continuous_tanh_exact.pow 2).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc 0 u) => hasDerivAt_sub_tanh x) hi
  simpa using h.symm

theorem tanh_cubic_remainder_eq_integral (u : ℝ) :
    u ^ 3 / 3 - (u - Real.tanh u) =
      ∫ x in (0 : ℝ)..u, x ^ 2 - Real.tanh x ^ 2 := by
  have hi : IntervalIntegrable (fun x => x ^ 2 - Real.tanh x ^ 2) volume 0 u :=
    ((continuous_id.pow 2).sub (continuous_tanh_exact.pow 2)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc 0 u) => hasDerivAt_cubic_gap x) hi
  simpa using h.symm

end CurieWeiss
