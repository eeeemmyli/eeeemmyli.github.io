module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceResponseProperties
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedCausality

/-! Literal source-coordinate equality hit, stopped transformed path and original
inverse-chart physical path. Infinity and initial-at-target are retained.
No law, SDE equivalence, a.s. hitting, or expectation identity is asserted. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private def paperEqualityHit (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  equalityHit (paperResponseMap p i W) (lampertiChart p 0)

private theorem paperEqualityHit_eq_canonical (p : Parameters) (i : Initial p)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : paperEqualityHit p i W=
      canonicalEqualityHit h hp (lampertiChart p (position p i.val))
        (paper_transformed_initial_bounds p i).1 (transformedDriftMap p) L hf hh
        (lampertiChart p 0) W := by
  change equalityHit (paperResponseMap p i W) (lampertiChart p 0)=_
  rw [paperResponseMap_eq_canonical p i h hp L hf hh W]
  rfl

private theorem paperEqualityHit_isStoppingTime (p : Parameters) (i : Initial p) :
    IsStoppingTime actualBrownianNatural (paperEqualityHit p i) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  have he : paperEqualityHit p i=canonicalEqualityHit h hp
      (lampertiChart p (position p i.val)) (paper_transformed_initial_bounds p i).1
      (transformedDriftMap p) L hf hh (lampertiChart p 0) :=
    funext (paperEqualityHit_eq_canonical p i h hp L hf hh)
  rw [he]
  exact canonicalEqualityHit_isStoppingTime h hp _ _ _ L hf hh _
    (paper_transformed_initial_bounds p i).2

private theorem paperEqualityHit_measurable (p : Parameters) (i : Initial p) :
    Measurable (paperEqualityHit p i) :=
  (paperEqualityHit_isStoppingTime p i).measurable'

private theorem paperEqualityHit_attained (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ))
    (hfin : paperEqualityHit p i W≠∞) :
    ∃ r : ℝ≥0, paperEqualityHit p i W=(r:ℝ≥0∞) ∧
      paperResponseMap p i W r=lampertiChart p 0 ∧
      ∀ q : ℝ≥0,paperResponseMap p i W q=lampertiChart p 0 → r≤q :=
  equalityHit_attained _ _ hfin

private def paperStoppedResponseMap (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) :
    C(ℝ≥0,ℝ) :=
  ⟨fun t => paperResponseMap p i W (boundedStopClock (paperEqualityHit p i W) t),
    (paperResponseMap p i W).continuous.comp (boundedStopClock_continuous _)⟩

private theorem paperStoppedResponseMap_eq_canonical (p : Parameters) (i : Initial p)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : paperStoppedResponseMap p i W=
      canonicalStoppedPath h hp (lampertiChart p (position p i.val))
        (paper_transformed_initial_bounds p i).1 (transformedDriftMap p) L hf hh
        (lampertiChart p 0) W := by
  ext t
  change paperResponseMap p i W (boundedStopClock (paperEqualityHit p i W) t)=_
  rw [paperResponseMap_eq_canonical p i h hp L hf hh W,
    paperEqualityHit_eq_canonical p i h hp L hf hh W]
  rfl

private theorem paperStoppedResponseMap_initial (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) : paperStoppedResponseMap p i W 0=lampertiChart p (position p i.val) := by
  change paperResponseMap p i W (boundedStopClock (paperEqualityHit p i W) 0)=_
  rw [boundedStopClock_zero,paperResponseMap_initial]

private theorem paperStoppedResponseMap_range (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    paperStoppedResponseMap p i W t∈Icc (-1:ℝ) (lampertiChart p 0) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  rw [paperStoppedResponseMap_eq_canonical p i h hp L hf hh W]
  exact ⟨canonicalStoppedPath_barrier h hp _ _ _ L hf hh _ W t,
    canonicalStoppedPath_upper h hp _ _ _ L hf hh _ (paper_transformed_initial_bounds p i).2 W t⟩

private theorem paperStoppedResponseMap_measurable (p : Parameters) (i : Initial p) :
    Measurable (paperStoppedResponseMap p i) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  have he : paperStoppedResponseMap p i=canonicalStoppedPath h hp
      (lampertiChart p (position p i.val)) (paper_transformed_initial_bounds p i).1
      (transformedDriftMap p) L hf hh (lampertiChart p 0) :=
    funext (paperStoppedResponseMap_eq_canonical p i h hp L hf hh)
  rw [he]
  exact canonicalStoppedPath_measurable h hp _ _ _ L hf hh _
    (paper_transformed_initial_bounds p i).2

private theorem paperStoppedResponseMap_measurable_natural (p : Parameters) (i : Initial p)
    (t : ℝ≥0) : Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => paperStoppedResponseMap p i W t) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  have he : paperStoppedResponseMap p i=canonicalStoppedPath h hp
      (lampertiChart p (position p i.val)) (paper_transformed_initial_bounds p i).1
      (transformedDriftMap p) L hf hh (lampertiChart p 0) :=
    funext (paperStoppedResponseMap_eq_canonical p i h hp L hf hh)
  rw [he]
  exact canonicalStoppedPath_measurable_natural h hp _ _ _ L hf hh _
    (paper_transformed_initial_bounds p i).2 t

private def paperStoppedPhysicalMap (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) :
    C(ℝ≥0,ℝ) :=
  ⟨fun t => inverseChart p (paperStoppedResponseMap p i W t),
    (inverseChart_continuous p).comp (paperStoppedResponseMap p i W).continuous⟩

private theorem paperStoppedPhysicalMap_initial (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) : paperStoppedPhysicalMap p i W 0=position p i.val := by
  change inverseChart p (paperStoppedResponseMap p i W 0)=_
  rw [paperStoppedResponseMap_initial]
  exact paper_inverse_initial p i

private theorem paperStoppedPhysicalMap_range (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) : paperStoppedPhysicalMap p i W t∈Icc (-1:ℝ) 0 :=
  paper_inverse_stopped_range p _ (paperStoppedResponseMap_range p i W t)

private theorem paperStoppedPhysicalMap_measurable_natural (p : Parameters) (i : Initial p)
    (t : ℝ≥0) : Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => paperStoppedPhysicalMap p i W t) :=
  (inverseChart_continuous p).measurable.comp (paperStoppedResponseMap_measurable_natural p i t)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
