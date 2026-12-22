module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCanonicalSolution
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceGreenMeanIdentity

/-! The exact already-audited manuscript physical realization is a genuine
solution of the approved source class. All nearest-state ties are retained.
This is an existence/model bridge, not arbitrary-solution uniqueness. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization
noncomputable section

private theorem paperStoppedPhysical_eq_generic (p : Parameters) (i : Initial p)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) :
    paperStoppedPhysicalMap p i W=
      genericCanonicalPhysical p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) h hp L hf hh W := by
  have he := paperStoppedResponseMap_eq_canonical p i h hp L hf hh W
  ext t
  change inverseChart p (paperStoppedResponseMap p i W t)=inverseChart p
    (canonicalStoppedPath h hp (lampertiChart p (position p i.val))
      (generic_source_initial_chart_bounds p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)).1
      (transformedDriftMap p) L hf hh (lampertiChart p 0) W t)
  rw [he]

private theorem paperStoppedPhysical_genuine_source_solution (p : Parameters) (i : Initial p) :
    ∃ R I : ContinuousPath → ContinuousPath,
      IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)
        pathLaw actualBrownianNatural (fun W : ContinuousPath => W)
        (paperStoppedPhysicalMap p i) R I := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let v : SourceInitial := ⟨position p i.val,paper_initial_mem p i⟩
  have he : paperStoppedPhysicalMap p i=genericCanonicalPhysical p v h hp L hf hh :=
    funext (paperStoppedPhysical_eq_generic p i h hp L hf hh)
  refine ⟨genericPhysicalCorrection p v h hp L hf hh,genericSigmaResidual p v h hp L hf hh,?_⟩
  rw [he]
  exact genericCanonicalSolution p v h hp L hf hh

private theorem paperStoppedPhysical_firstZeroHit (p : Parameters) (i : Initial p)
    (W : ContinuousPath) :
    firstZeroHit (paperStoppedPhysicalMap p i W)=paperEqualityHit p i W := by
  change equalityHit (paperStoppedPhysicalMap p i W) 0=paperEqualityHit p i W
  exact paperStoppedPhysicalMap_hit_identity p i W

private theorem paperStoppedPhysical_firstZeroHit_mean_GD (p : Parameters) (i : Initial p) :
    (∫ W : ContinuousPath,(firstZeroHit (paperStoppedPhysicalMap p i W)).toReal ∂pathLaw)=GD p i := by
  have he : (fun W : ContinuousPath => firstZeroHit (paperStoppedPhysicalMap p i W))=paperEqualityHit p i :=
    funext (paperStoppedPhysical_firstZeroHit p i)
  change (∫ W : ContinuousPath,((fun V : ContinuousPath => firstZeroHit (paperStoppedPhysicalMap p i V)) W).toReal ∂pathLaw)=GD p i
  rw [he]
  exact paper_first_hit_mean_eq_GD p i

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
