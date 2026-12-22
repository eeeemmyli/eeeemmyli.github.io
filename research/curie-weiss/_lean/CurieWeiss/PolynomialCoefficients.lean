module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
Polynomial integral identities in Q12-Q13.

Intuition: after the near-critical rescaling, the leading profile is
x - x^3/3 on the fixed interval [0,sqrt(3)].
Strategy: prove exact polynomial antiderivatives, apply the fundamental
theorem of calculus, and evaluate even endpoint powers using sqrt(3)^2=3.

These identities verify the integral coefficients 3/40, 27/200 and 3/8.
They do NOT verify the scaling argument, moving endpoint bounds or the
uniform remainder in the full barrier expansion.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace CurieWeiss

noncomputable section

def cubicProfile (x : ℝ) : ℝ := x - x ^ 3 / 3

@[fun_prop] theorem continuous_cubicProfile : Continuous cubicProfile := by
  unfold cubicProfile
  fun_prop

private theorem sqrt_three_even_powers :
    (Real.sqrt (3 : ℝ)) ^ 4 = 9 ∧
    (Real.sqrt (3 : ℝ)) ^ 6 = 27 ∧
    (Real.sqrt (3 : ℝ)) ^ 8 = 81 ∧
    (Real.sqrt (3 : ℝ)) ^ 10 = 243 ∧
    (Real.sqrt (3 : ℝ)) ^ 12 = 729 := by
  have hp (n : ℕ) : (Real.sqrt (3 : ℝ)) ^ (2 * n) = (3 : ℝ) ^ n := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  have h4 := hp 2
  have h6 := hp 3
  have h8 := hp 4
  have h10 := hp 5
  have h12 := hp 6
  norm_num at h4 h6 h8 h10 h12
  exact ⟨h4, h6, h8, h10, h12⟩

theorem leading_barrier_polynomial_integral :
    (1 / 3 : ℝ) * (∫ x in (0 : ℝ)..Real.sqrt 3, cubicProfile x ^ 3) = 3 / 40 := by
  let P : ℝ → ℝ := fun x => x ^ 4 / 4 - x ^ 6 / 6 + x ^ 8 / 24 - x ^ 10 / 270
  have hderiv (x : ℝ) : HasDerivAt P (cubicProfile x ^ 3) x := by
    dsimp only [P, cubicProfile]
    convert (((((hasDerivAt_id x).pow 4).div_const 4).sub
      (((hasDerivAt_id x).pow 6).div_const 6)).add
      (((hasDerivAt_id x).pow 8).div_const 24)).sub
      (((hasDerivAt_id x).pow 10).div_const 270) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  have hi : IntervalIntegrable (fun x => cubicProfile x ^ 3) volume 0 (Real.sqrt 3) :=
    (by fun_prop : Continuous (fun x => cubicProfile x ^ 3)).intervalIntegrable _ _
  have H : (∫ x in (0 : ℝ)..Real.sqrt 3, cubicProfile x ^ 3) = P (Real.sqrt 3) - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hi
  obtain ⟨h4, h6, h8, h10, h12⟩ := sqrt_three_even_powers
  rw [H]
  dsimp only [P]
  norm_num [h4, h6, h8, h10]

theorem next_barrier_polynomial_integral :
    (∫ x in (0 : ℝ)..Real.sqrt 3, cubicProfile x ^ 2 * (x ^ 5 / 5)) = 27 / 200 := by
  let P : ℝ → ℝ := fun x => x ^ 8 / 40 - x ^ 10 / 75 + x ^ 12 / 540
  have hderiv (x : ℝ) : HasDerivAt P (cubicProfile x ^ 2 * (x ^ 5 / 5)) x := by
    dsimp only [P, cubicProfile]
    convert ((((hasDerivAt_id x).pow 8).div_const 40).sub
      (((hasDerivAt_id x).pow 10).div_const 75)).add
      (((hasDerivAt_id x).pow 12).div_const 540) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  have hi : IntervalIntegrable (fun x => cubicProfile x ^ 2 * (x ^ 5 / 5)) volume 0
      (Real.sqrt 3) :=
    (by fun_prop : Continuous (fun x => cubicProfile x ^ 2 * (x ^ 5 / 5))).intervalIntegrable _ _
  have H : (∫ x in (0 : ℝ)..Real.sqrt 3, cubicProfile x ^ 2 * (x ^ 5 / 5)) =
      P (Real.sqrt 3) - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hi
  obtain ⟨h4, h6, h8, h10, h12⟩ := sqrt_three_even_powers
  rw [H]
  dsimp only [P]
  norm_num [h8, h10, h12]

theorem prefactor_residual_polynomial_integral :
    (∫ x in (0 : ℝ)..Real.sqrt 3, x * cubicProfile x ^ 2) = 3 / 8 := by
  let P : ℝ → ℝ := fun x => x ^ 4 / 4 - x ^ 6 / 9 + x ^ 8 / 72
  have hderiv (x : ℝ) : HasDerivAt P (x * cubicProfile x ^ 2) x := by
    dsimp only [P, cubicProfile]
    convert ((((hasDerivAt_id x).pow 4).div_const 4).sub
      (((hasDerivAt_id x).pow 6).div_const 9)).add
      (((hasDerivAt_id x).pow 8).div_const 72) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  have hi : IntervalIntegrable (fun x => x * cubicProfile x ^ 2) volume 0 (Real.sqrt 3) :=
    (by fun_prop : Continuous (fun x => x * cubicProfile x ^ 2)).intervalIntegrable _ _
  have H : (∫ x in (0 : ℝ)..Real.sqrt 3, x * cubicProfile x ^ 2) =
      P (Real.sqrt 3) - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hi
  obtain ⟨h4, h6, h8, h10, h12⟩ := sqrt_three_even_powers
  rw [H]
  dsimp only [P]
  norm_num [h4, h6, h8]

end

end CurieWeiss
