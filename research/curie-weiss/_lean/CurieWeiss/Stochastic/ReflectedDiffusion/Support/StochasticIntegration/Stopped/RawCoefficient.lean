module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.RawNaturalAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StrictStoppedCoefficient
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Probability.Process.Stopping

/-! Actual raw-natural stopped coefficient facts. Full-past factors occur
only as existential proof witnesses, never as a chosen model definition.
The strict convention is 1_{t<tau}; tau may be infinite. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actualBrownianNatural_eq_comap (t : ℝ≥0) :
    actualBrownianNatural t = MeasurableSpace.comap
      (fun w : C(ℝ≥0, ℝ) => fun r : Iic t => w r.val) inferInstance :=
  Filtration.natural_eq_comap
    (fun s : ℝ≥0 => fun w : C(ℝ≥0, ℝ) => w s)
    (fun s => (ContinuousMap.measurable_eval s).stronglyMeasurable) t

private theorem actual_strict_survival_natural (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (hτ : IsStoppingTime actualBrownianNatural τ) (t : ℝ≥0) :
    MeasurableSet[actualBrownianNatural t] {w | (t : ℝ≥0∞) < τ w} :=
  hτ.measurableSet_gt t

private theorem actual_strict_stopped_coefficient_measurable_natural
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (t : ℝ≥0) (a : (Iic t → ℝ) → ℝ) (ha : Measurable a) :
    Measurable[actualBrownianNatural t]
      (fun w : C(ℝ≥0, ℝ) => strictStoppedValue t (τ w) (a (fun r : Iic t => w r.val))) := by
  letI : MeasurableSpace C(ℝ≥0, ℝ) := actualBrownianNatural t
  have hp : Measurable[actualBrownianNatural t]
      (fun w : C(ℝ≥0, ℝ) => fun r : Iic t => w r.val) :=
    Measurable.of_eval (fun r => actualBrownianNatural_observation r.val t r.property)
  change Measurable[actualBrownianNatural t] (fun w : C(ℝ≥0, ℝ) =>
    if (t : ℝ≥0∞) < τ w then a (fun r : Iic t => w r.val) else 0)
  exact Measurable.ite (actual_strict_survival_natural τ hτ t) (ha.comp hp) measurable_const

private theorem actual_strict_stopped_coefficient_memLp
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (t : ℝ≥0) (a : (Iic t → ℝ) → ℝ)
    (hA : MemLp (fun w : C(ℝ≥0, ℝ) => a (fun r : Iic t => w r.val)) 2 pathLaw) :
    MemLp (fun w : C(ℝ≥0, ℝ) => strictStoppedValue t (τ w)
      (a (fun r : Iic t => w r.val))) 2 pathLaw := by
  have hs : MeasurableSet {w : C(ℝ≥0, ℝ) | (t : ℝ≥0∞) < τ w} :=
    (actualBrownianNatural.le t) _ (actual_strict_survival_natural τ hτ t)
  have he := MemLp.indicator hs.nullMeasurableSet hA
  have hefun : ({w : C(ℝ≥0, ℝ) | (t : ℝ≥0∞) < τ w}.indicator
      (fun w : C(ℝ≥0, ℝ) => a (fun r : Iic t => w r.val))) =
      (fun w : C(ℝ≥0, ℝ) => strictStoppedValue t (τ w) (a (fun r : Iic t => w r.val))) := by
    funext w
    rw [Set.indicator_apply]
    rfl
  rw [hefun] at he
  exact he

private theorem actual_strict_stopped_coefficient_factor
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (t : ℝ≥0) (a : (Iic t → ℝ) → ℝ) (ha : Measurable a)
    (hA : MemLp (fun w : C(ℝ≥0, ℝ) => a (fun r : Iic t => w r.val)) 2 pathLaw) :
    ∃ g : (Iic t → ℝ) → ℝ, Measurable g ∧
      (∀ w : C(ℝ≥0, ℝ), g (fun r : Iic t => w r.val) =
        strictStoppedValue t (τ w) (a (fun r : Iic t => w r.val))) ∧
      MemLp (fun w : C(ℝ≥0, ℝ) => g (fun r : Iic t => w r.val)) 2 pathLaw := by
  have hm := actual_strict_stopped_coefficient_measurable_natural τ hτ t a ha
  rw [actualBrownianNatural_eq_comap] at hm
  obtain ⟨g,hg,he⟩ := hm.exists_eq_measurable_comp
  have hev (w : C(ℝ≥0, ℝ)) : g (fun r : Iic t => w r.val) =
      strictStoppedValue t (τ w) (a (fun r : Iic t => w r.val)) :=
    (congrFun he w).symm
  refine ⟨g,hg,hev,?_⟩
  have hefun : (fun w : C(ℝ≥0, ℝ) => g (fun r : Iic t => w r.val)) =
      (fun w : C(ℝ≥0, ℝ) => strictStoppedValue t (τ w) (a (fun r : Iic t => w r.val))) := funext hev
  rw [hefun]
  exact actual_strict_stopped_coefficient_memLp τ hτ t a hA

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
