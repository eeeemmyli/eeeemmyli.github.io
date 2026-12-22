module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceGeometry
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.GlobalUniqueness

/-! Exact-source global reflected integral equation. Auxiliary Lipschitz and
short-step witnesses are discharged inside the proof, not model parameters.
This proves pathwise ODE well-posedness, not stochastic SDE identification. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paper_global_reflected_existsUnique (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) :
    let D : C(ℝ≥0,ℝ) :=
      ⟨fun t => lampertiChart p (position p i.val)+(W t-W 0),by fun_prop⟩
    ∃! Z : C(ℝ≥0,ℝ), ∀ t : ℝ≥0,
      Z t=curveDriftInput D Z (transformedDriftMap p) t+
        regulator (curveDriftInput D Z (transformedDriftMap p)) t := by
  let D : C(ℝ≥0,ℝ) :=
    ⟨fun t => lampertiChart p (position p i.val)+(W t-W 0),by fun_prop⟩
  change ∃! Z : C(ℝ≥0,ℝ), ∀ t : ℝ≥0,
    Z t=curveDriftInput D Z (transformedDriftMap p) t+
      regulator (curveDriftInput D Z (transformedDriftMap p)) t
  have hD : -1≤D 0 := by
    change -1≤lampertiChart p (position p i.val)+(W 0-W 0)
    simpa only [sub_self,add_zero] using (paper_transformed_initial_bounds p i).1
  obtain ⟨L,hL⟩ := transformedDrift_lipschitz p
  let h : ℝ≥0 := 1/(4*(L+1))
  have hd : (0 : ℝ≥0)<4*(L+1) := by positivity
  have hp : 0<h := by dsimp [h]; positivity
  have hh : 2*(L*h)<1 := by
    dsimp only [h]
    calc
      _ = (2*L)/(4*(L+1)) := by ring
      _ < 1 := (div_lt_one hd).mpr (by
        exact_mod_cast (show (2:ℝ)*(L:ℝ)<4*((L:ℝ)+1) by
          nlinarith [L.coe_nonneg]))
  refine ⟨globalReflectedCurve h hp D hD (transformedDriftMap p) L hL hh,?_,?_⟩
  · intro t
    exact globalReflectedCurve_equation h hp D hD (transformedDriftMap p) L hL hh t
  · intro Z hZ
    exact globalReflectedCurve_unique h hp D hD (transformedDriftMap p) L hL hh Z hZ

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
