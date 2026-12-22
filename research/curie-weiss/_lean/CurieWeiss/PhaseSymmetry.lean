module

public import CurieWeiss.IntegratedPhase

/-! Exact evenness needed to use the positive-well phase at the negative well. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace CurieWeiss

theorem exactPotentialSlope_odd (N : ℕ) (β x : ℝ) :
    -exactDrift N β (-x) / exactAmplitude N β (-x) =
      -(-exactDrift N β x / exactAmplitude N β x) := by
  rw [exactDrift_odd, exactAmplitude_even]
  ring

theorem exactPotential_even (N : ℕ) (β x : ℝ) : exactPotential N β (-x) = exactPotential N β x := by
  let f : ℝ → ℝ := fun y => -exactDrift N β y / exactAmplitude N β y
  have hc : (∫ y in (0 : ℝ)..x, f (-y)) = ∫ y in (-x)..(0 : ℝ), f y := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := x))
  have ho : (∫ y in (0 : ℝ)..x, f (-y)) = -(∫ y in (0 : ℝ)..x, f y) := by
    calc
      _ = ∫ y in (0 : ℝ)..x, -f y := by
        apply congrArg (fun G : ℝ → ℝ => ∫ y in (0 : ℝ)..x, G y)
        funext y
        exact exactPotentialSlope_odd N β y
      _ = _ := intervalIntegral.integral_neg
  change (∫ y in (0 : ℝ)..(-x), f y) = ∫ y in (0 : ℝ)..x, f y
  rw [intervalIntegral.integral_symm (-x) 0, ← hc, ho, neg_neg]

theorem entropyPotential_even (β x : ℝ) : entropyPotential β (-x) = entropyPotential β x := by
  unfold entropyPotential
  have hp : 1 + -x = 1 - x := by ring
  have hm : 1 - -x = 1 + x := by ring
  rw [hp, hm, neg_sq]
  ring

theorem exactAdjustedPotential_even (N : ℕ) (β x : ℝ) :
    adjustedPotential N β (exactPotential N β) (-x) =
      adjustedPotential N β (exactPotential N β) x := by
  unfold adjustedPotential
  rw [exactPotential_even, mul_neg, Real.cosh_neg]

end CurieWeiss
