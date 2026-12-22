module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalDrivingMap
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Adapted

/-! Actual raw-natural adaptedness derived from genuine pointwise causality
and Borel measurability. No adaptedness or factorization conclusion is supplied
as a model premise. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def actualBrownianNatural : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) :=
  Filtration.natural (fun t : ℝ≥0 => fun W : C(ℝ≥0,ℝ) => W t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

private theorem actualBrownianNatural_observation (s t : ℝ≥0) (hst : s≤t) :
    Measurable[actualBrownianNatural t] (fun W : C(ℝ≥0,ℝ) => W s) := by
  have H : StronglyMeasurable[actualBrownianNatural s] (fun W : C(ℝ≥0,ℝ) => W s) :=
    Filtration.stronglyAdapted_natural
      (fun r : ℝ≥0 => (ContinuousMap.measurable_eval r).stronglyMeasurable) s
  exact H.measurable.mono ((actualBrownianNatural).mono hst) le_rfl

private def cutoffDriver (t : ℝ≥0) (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun r => W (min r t),by fun_prop⟩

private theorem cutoffDriver_measurable_natural (t : ℝ≥0) :
    Measurable[actualBrownianNatural t] (cutoffDriver t) := by
  letI : MeasurableSpace C(ℝ≥0,ℝ) := actualBrownianNatural t
  apply ContinuousMap.measurable_iff_eval.mpr
  intro r
  change Measurable[actualBrownianNatural t] (fun W : C(ℝ≥0,ℝ) => W (min r t))
  exact actualBrownianNatural_observation (min r t) t (min_le_right _ _)

private theorem canonicalResponse_measurable_natural (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => canonicalResponseMap h hp z hz f L hf hh W t) := by
  have heval := (ContinuousMap.measurable_eval t).comp
    (canonicalResponseMap_measurable h hp z hz f L hf hh)
  have hm := heval.comp (cutoffDriver_measurable_natural t)
  have he : (fun W : C(ℝ≥0,ℝ) => canonicalResponseMap h hp z hz f L hf hh W t) =
      (fun W : C(ℝ≥0,ℝ) => canonicalResponseMap h hp z hz f L hf hh (cutoffDriver t W) t) := by
    funext W
    have hpast : ∀ r≤t, W r=cutoffDriver t W r := by
      intro r hr
      change W r=W (min r t)
      rw [min_eq_left hr]
    have H := canonicalResponseMap_causal h hp z hz f L hf hh W (cutoffDriver t W) t hpast
    exact congrArg (fun Q : C(Icc 0 t,ℝ) => Q ⟨t,zero_le,le_rfl⟩) H
  rw [he]
  exact hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
