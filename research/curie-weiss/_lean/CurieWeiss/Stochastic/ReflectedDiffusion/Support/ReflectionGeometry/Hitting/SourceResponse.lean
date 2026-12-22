module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceWellposedness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalDrivingMap

/-! Private unique source response, chosen only from proved global unique
existence. The full characterization and bridge to every valid auxiliary
construction are one semantic unit. No source-SDE identification is asserted. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private def paperResponseMap (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) :
    C(ℝ≥0,ℝ) := Classical.choose (paper_global_reflected_existsUnique p i W)

private theorem paperResponseMap_characterization (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) :
    let D : C(ℝ≥0,ℝ) :=
      ⟨fun t => lampertiChart p (position p i.val)+(W t-W 0),by fun_prop⟩
    (∀ t : ℝ≥0, paperResponseMap p i W t=
      curveDriftInput D (paperResponseMap p i W) (transformedDriftMap p) t+
        regulator (curveDriftInput D (paperResponseMap p i W) (transformedDriftMap p)) t) ∧
    ∀ Z : C(ℝ≥0,ℝ),
      (∀ t : ℝ≥0, Z t=curveDriftInput D Z (transformedDriftMap p) t+
        regulator (curveDriftInput D Z (transformedDriftMap p)) t) ↔ Z=paperResponseMap p i W := by
  have H := Classical.choose_spec (paper_global_reflected_existsUnique p i W)
  refine ⟨H.1,fun Z => ⟨fun hZ => H.2 Z hZ,?_⟩⟩
  rintro rfl
  exact H.1

private theorem paperResponseMap_eq_canonical (p : Parameters) (i : Initial p)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) :
    paperResponseMap p i W=canonicalResponseMap h hp (lampertiChart p (position p i.val))
      (paper_transformed_initial_bounds p i).1 (transformedDriftMap p) L hf hh W := by
  symm
  apply ((paperResponseMap_characterization p i W).2 _).mp
  intro t
  exact globalReflectedCurve_equation h hp
    (canonicalDriver (lampertiChart p (position p i.val))
      (paper_transformed_initial_bounds p i).1 W).val
    (canonicalDriver (lampertiChart p (position p i.val))
      (paper_transformed_initial_bounds p i).1 W).property (transformedDriftMap p) L hf hh t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
