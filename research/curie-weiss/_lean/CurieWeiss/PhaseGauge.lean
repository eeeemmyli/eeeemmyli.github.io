module

public import CurieWeiss.HyperbolicAlgebra

/-!
Exact components of the direct speed-scale proof, equations (4)-(5).

Intuition: moving log(cosh(beta*x))/N from the diffusion potential into
both amplitudes preserves the Green integral exactly. The remaining slope
difference exposes the finite-N cancellation before any localization.
Strategy: prove denominator positivity from the actual finite-N coefficients,
derive the Mobius slope identity, and check both density identities and the
full double-integral rewrite pointwise.

No uniform mass/scale comparison or asymptotic error is assumed or claimed.
The exact Green integral still requires a separate stochastic MFPT theorem.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

noncomputable section

def thermodynamicSlope (β m : ℝ) : ℝ := Real.artanh m - β * m

def reducedSlope (β m : ℝ) : ℝ :=
  (m - localTanh β m) / (1 - m * localTanh β m)

theorem one_sub_mul_tanh_pos (β m : ℝ) (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 < 1 - m * localTanh β m := by
  have hmabs : |m| ≤ 1 := abs_le.mpr ⟨hm0, hm1⟩
  have hp : |m * localTanh β m| < 1 := by
    rw [abs_mul]
    calc
      |m| * |localTanh β m| ≤ 1 * |localTanh β m| :=
        mul_le_mul_of_nonneg_right hmabs (abs_nonneg _)
      _ < 1 := by simpa only [one_mul, localTanh] using Real.abs_tanh_lt_one (β * m)
  have h := (le_abs_self (m * localTanh β m)).trans_lt hp
  linarith

theorem reducedSlope_eq_tanh (β m : ℝ) (hm : m ∈ Ioo (-1) 1) :
    reducedSlope β m = Real.tanh (thermodynamicSlope β m) := by
  unfold reducedSlope thermodynamicSlope localTanh
  rw [tanh_sub_exact, Real.tanh_artanh hm]

theorem mobius_numerator_denominator_pos (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 < (1 - m * localTanh β m) +
      finiteQ N β * localTanh β m * (m - localTanh β m) := by
  have h1 := (finite_factor_denominators_pos N β m).1
  have hmg := effective_denominator_pos N β m hN hm0 hm1
  have heq : (1 - finiteQ N β * localTanh β m ^ 2) *
      (1 - m * effectiveTanh N β m) =
      (1 - m * localTanh β m) +
        finiteQ N β * localTanh β m * (m - localTanh β m) := by
    have h1' : 0 < 1 - localTanh β m ^ 2 * finiteQ N β := by nlinarith only [h1]
    unfold effectiveTanh
    field_simp [h1.ne', h1'.ne']
    ring
  rw [← heq]
  exact mul_pos h1 hmg

theorem reduced_denominator_pos (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 < 1 + finiteQ N β * localTanh β m * reducedSlope β m := by
  have hmt := one_sub_mul_tanh_pos β m hm0 hm1
  have hD := mobius_numerator_denominator_pos N β m hN hm0 hm1
  have heq : (1 + finiteQ N β * localTanh β m * reducedSlope β m) *
      (1 - m * localTanh β m) =
      (1 - m * localTanh β m) +
        finiteQ N β * localTanh β m * (m - localTanh β m) := by
    have hmt' : 0 < 1 - localTanh β m * m := by nlinarith only [hmt]
    unfold reducedSlope
    field_simp [hmt.ne', hmt'.ne']
  have hp : 0 < (1 + finiteQ N β * localTanh β m * reducedSlope β m) *
      (1 - m * localTanh β m) := by
    rw [heq]
    exact hD
  exact (mul_pos_iff_of_pos_right hmt).mp hp

/-- Q6 / direct (5), expressed through the actual drift and amplitude. -/
theorem exact_potential_slope_mobius (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    -exactDrift N β m / exactAmplitude N β m =
      (reducedSlope β m + finiteQ N β * localTanh β m) /
        (1 + finiteQ N β * localTanh β m * reducedSlope β m) := by
  have h1 := (finite_factor_denominators_pos N β m).1
  have hmg := effective_denominator_pos N β m hN hm0 hm1
  have hmt := one_sub_mul_tanh_pos β m hm0 hm1
  have hD := mobius_numerator_denominator_pos N β m hN hm0 hm1
  have hz := reduced_denominator_pos N β m hN hm0 hm1
  rw [exact_potential_slope N β m hN hm0 hm1]
  calc
    (m - effectiveTanh N β m) / (1 - m * effectiveTanh N β m) =
      ((m - localTanh β m) + finiteQ N β * localTanh β m * (1 - m * localTanh β m)) /
        ((1 - m * localTanh β m) + finiteQ N β * localTanh β m * (m - localTanh β m)) := by
      apply (div_eq_div_iff (ne_of_gt hmg) (ne_of_gt hD)).2
      have h1' : 0 < 1 - localTanh β m ^ 2 * finiteQ N β := by nlinarith only [h1]
      unfold effectiveTanh
      field_simp [h1.ne', h1'.ne']
      ring
    _ = _ := by
      apply (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hz)).2
      have hmt' : 0 < 1 - localTanh β m * m := by nlinarith only [hmt]
      unfold reducedSlope
      field_simp [hmt.ne', hmt'.ne']

/-- Exact slope decomposition underlying direct equation (5). -/
theorem exact_adjusted_slope_difference (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    -exactDrift N β m / exactAmplitude N β m -
        (β / (N : ℝ)) * localTanh β m - thermodynamicSlope β m =
      (reducedSlope β m - thermodynamicSlope β m) +
        (finiteQ N β - β / (N : ℝ)) * localTanh β m -
        finiteQ N β * localTanh β m * reducedSlope β m ^ 2 -
        finiteQ N β ^ 2 * localTanh β m ^ 2 * reducedSlope β m *
          (1 - reducedSlope β m ^ 2) /
          (1 + finiteQ N β * localTanh β m * reducedSlope β m) := by
  have hz := reduced_denominator_pos N β m hN hm0 hm1
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [exact_potential_slope_mobius N β m hN hm0 hm1]
  have hz' : 0 < 1 + reducedSlope β m * finiteQ N β * localTanh β m := by
    nlinarith only [hz]
  field_simp [hz.ne', hz'.ne', hNr]
  ring

def exactPotential (N : ℕ) (β x : ℝ) : ℝ :=
  ∫ m in (0 : ℝ)..x, -exactDrift N β m / exactAmplitude N β m

def adjustedPotential (N : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  V x - Real.log (Real.cosh (β * x)) / (N : ℝ)

theorem exactPotential_zero (N : ℕ) (β : ℝ) : exactPotential N β 0 = 0 := by
  simp [exactPotential]

theorem exp_adjustedPotential (N : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : ℝ) (hN : 0 < N) :
    Real.exp ((N : ℝ) * adjustedPotential N β V x) =
      Real.exp ((N : ℝ) * V x) / Real.cosh (β * x) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have harg : (N : ℝ) * adjustedPotential N β V x =
      (N : ℝ) * V x - Real.log (Real.cosh (β * x)) := by
    unfold adjustedPotential
    field_simp [hNr]
  rw [harg, Real.exp_sub, Real.exp_log (Real.cosh_pos _)]

theorem scale_density_gauge (N : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : ℝ) (hN : 0 < N) :
    Real.exp ((N : ℝ) * V x) =
      Real.cosh (β * x) * Real.exp ((N : ℝ) * adjustedPotential N β V x) := by
  rw [exp_adjustedPotential N β V x hN]
  field_simp [ne_of_gt (Real.cosh_pos (β * x))]

theorem speed_density_gauge (N : ℕ) (β : ℝ) (a V : ℝ → ℝ) (x : ℝ) (hN : 0 < N) :
    (a x)⁻¹ * Real.exp (-((N : ℝ) * V x)) =
      (a x * Real.cosh (β * x))⁻¹ *
        Real.exp (-((N : ℝ) * adjustedPotential N β V x)) := by
  by_cases ha : a x = 0
  · simp [ha]
  · simp only [Real.exp_neg, exp_adjustedPotential N β V x hN]
    field_simp [ha, ne_of_gt (Real.cosh_pos (β * x)), Real.exp_ne_zero]

/-- The exact double integral is unchanged by the gauge representation. -/
theorem green_integral_gauge (N : ℕ) (β : ℝ) (a V : ℝ → ℝ) (xi : ℝ) (hN : 0 < N) :
    (N : ℝ) * (∫ y in xi..(0 : ℝ), Real.exp ((N : ℝ) * V y) *
      (∫ x in (-1 : ℝ)..y, (a x)⁻¹ * Real.exp (-((N : ℝ) * V x)))) =
    (N : ℝ) * (∫ y in xi..(0 : ℝ), Real.cosh (β * y) *
      Real.exp ((N : ℝ) * adjustedPotential N β V y) *
      (∫ x in (-1 : ℝ)..y, (a x * Real.cosh (β * x))⁻¹ *
        Real.exp (-((N : ℝ) * adjustedPotential N β V x)))) := by
  have hi (y : ℝ) :
      (∫ x in (-1 : ℝ)..y, (a x)⁻¹ * Real.exp (-((N : ℝ) * V x))) =
      (∫ x in (-1 : ℝ)..y, (a x * Real.cosh (β * x))⁻¹ *
        Real.exp (-((N : ℝ) * adjustedPotential N β V x))) := by
    apply congrArg (fun f : ℝ → ℝ => ∫ x in (-1 : ℝ)..y, f x)
    funext x
    exact speed_density_gauge N β a V x hN
  apply congrArg (fun f : ℝ → ℝ => (N : ℝ) * ∫ y in xi..(0 : ℝ), f y)
  funext y
  rw [hi y, scale_density_gauge N β V y hN]

end

end CurieWeiss
