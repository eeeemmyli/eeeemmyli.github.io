module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawCoefficient
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StoppedMesh

/-! Actual integrated canonical straddle-width bound. Tau need not be
finite or atomless; stopping measurability derives every finite-grid
indicator's integrability before sum/integral interchange. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def actualStraddleIndicator (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (i : Fin (2^n*2^r)) (w : C(ℝ≥0, ℝ)) : ℝ :=
  if ((dyadicProductCoarseTime T n r i).val : ℝ≥0∞) < τ w ∧
    τ w ≤ ((dyadicProductFineTime T n r i).val : ℝ≥0∞) then 1 else 0

private theorem actualStraddleIndicator_measurable (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (i : Fin (2^n*2^r)) : Measurable (actualStraddleIndicator T n r τ i) := by
  have hc : MeasurableSet {w : C(ℝ≥0, ℝ) |
      ((dyadicProductCoarseTime T n r i).val : ℝ≥0∞) < τ w} :=
    (actualBrownianNatural.le _) _ (hτ.measurableSet_gt _)
  have hf : MeasurableSet {w : C(ℝ≥0, ℝ) |
      τ w ≤ ((dyadicProductFineTime T n r i).val : ℝ≥0∞)} :=
    (actualBrownianNatural.le _) _ (hτ.measurableSet_le _)
  change Measurable (fun w : C(ℝ≥0, ℝ) =>
    if ((dyadicProductCoarseTime T n r i).val : ℝ≥0∞) < τ w ∧
      τ w ≤ ((dyadicProductFineTime T n r i).val : ℝ≥0∞) then (1 : ℝ) else 0)
  exact Measurable.ite (hc.inter hf) measurable_const measurable_const

private theorem actualStraddleIndicator_integrable (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (i : Fin (2^n*2^r)) : Integrable (actualStraddleIndicator T n r τ i) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  apply (integrable_const (1 : ℝ)).mono'
    (actualStraddleIndicator_measurable T n r τ hτ i).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun w => by
    unfold actualStraddleIndicator
    split_ifs <;> norm_num)

private theorem actual_integrated_straddle_width (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ) :
    (∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ) *
      ∫ w : C(ℝ≥0, ℝ), actualStraddleIndicator T n r τ i w ∂pathLaw) ≤
      (dyadicStepWidth T n : ℝ) := by
  classical
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hi (i : Fin (2^n*2^r)) := actualStraddleIndicator_integrable T n r τ hτ i
  have hs : Integrable (fun w : C(ℝ≥0, ℝ) =>
      ∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*actualStraddleIndicator T n r τ i w) pathLaw :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
  have hb (w : C(ℝ≥0, ℝ)) :
      (∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*actualStraddleIndicator T n r τ i w) ≤
      (dyadicStepWidth T n : ℝ) := by
    have he := actual_dyadic_flat_straddle_width T n r (τ w)
    have heq : (∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*actualStraddleIndicator T n r τ i w) =
        ∑ i : Fin (2^n*2^r),
        if ((dyadicProductCoarseTime T n r i).val : ℝ≥0∞) < τ w ∧
          τ w ≤ ((dyadicProductFineTime T n r i).val : ℝ≥0∞)
        then (dyadicStepWidth T (n+r) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold actualStraddleIndicator
      split_ifs <;> simp only [mul_one,mul_zero]
    rw [heq]
    exact he
  have he := integral_mono hs (integrable_const (dyadicStepWidth T n : ℝ)) hb
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)] at he
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at he
  exact he

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
