module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceHitIdentification

/-! Original-inverse physical stopped path: Borel realization, exact
absorption and actual raw-natural physical zero-hit stopping property.
No reflected-SDE or expected-hitting-time identification is asserted. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paperStoppedPhysicalMap_measurable (p : Parameters) (i : Initial p) :
    Measurable (paperStoppedPhysicalMap p i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (inverseChart_continuous p).measurable.comp
    ((ContinuousMap.measurable_eval t).comp (paperStoppedResponseMap_measurable p i))

private theorem paperStoppedPhysicalMap_before (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) (ht : (t:ℝ≥0∞)≤paperEqualityHit p i W) :
    paperStoppedPhysicalMap p i W t=inverseChart p (paperResponseMap p i W t) := by
  change inverseChart p (paperStoppedResponseMap p i W t)=_
  rw [paperStoppedResponseMap_before p i W t ht]

private theorem paperStoppedPhysicalMap_after (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) (ht : paperEqualityHit p i W≤(t:ℝ≥0∞)) :
    paperStoppedPhysicalMap p i W t=0 := by
  change inverseChart p (paperStoppedResponseMap p i W t)=0
  rw [paperStoppedResponseMap_after p i W t ht]
  exact inverseChart_chart p 0

private theorem paperStoppedPhysicalMap_causal (p : Parameters) (i : Initial p)
    (W V : C(ℝ≥0,ℝ)) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    paperStoppedPhysicalMap p i W T=paperStoppedPhysicalMap p i V T := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  change inverseChart p (paperStoppedResponseMap p i W T)=
    inverseChart p (paperStoppedResponseMap p i V T)
  rw [paperStoppedResponseMap_eq_canonical p i h hp L hf hh W,
    paperStoppedResponseMap_eq_canonical p i h hp L hf hh V]
  exact congrArg (inverseChart p)
    (canonicalStoppedPath_causal h hp _ _ _ L hf hh _ W V T hWV)

private theorem paperStoppedPhysical_zero_hit_isStoppingTime (p : Parameters) (i : Initial p) :
    IsStoppingTime actualBrownianNatural
      (fun W : C(ℝ≥0,ℝ) => equalityHit (paperStoppedPhysicalMap p i W) 0) := by
  have he : (fun W : C(ℝ≥0,ℝ) => equalityHit (paperStoppedPhysicalMap p i W) 0)=
      paperEqualityHit p i := funext (paperStoppedPhysicalMap_hit_identity p i)
  rw [he]
  exact paperEqualityHit_isStoppingTime p i

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
