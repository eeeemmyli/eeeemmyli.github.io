module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.TransformedDrift
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.HorizonPicard

/-! Actual exact finite-N transformed drift in the local reflected Picard
construction. Short-time choice is discharged for every original parameter;
there is no additional N/delta assumption. No global SDE is asserted. -/
set_option autoImplicit false
open CurieWeiss.Physical Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private def transformedDriftMap (p : Parameters) : C(ℝ, ℝ) :=
  ⟨transformedDrift p, by
    obtain ⟨L,hL⟩ := transformedDrift_lipschitz p
    exact hL.continuous⟩

private theorem actual_local_reflected_existsUnique (p : Parameters) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ W : C(Icc 0 T, ℝ),
      ∃! Y : C(Icc 0 T, ℝ), horizonPicard T (transformedDriftMap p) W Y = Y := by
  obtain ⟨L,hL⟩ := transformedDrift_lipschitz p
  let T : ℝ≥0 := 1/(4*(L+1))
  have hd : (0 : ℝ≥0) < 4*(L+1) := by positivity
  have ht : 0 < T := by dsimp [T]; positivity
  have hc : 2*(L*T) < 1 := by
    dsimp only [T]
    calc
      _ = (2*L)/(4*(L+1)) := by ring
      _ < 1 := (div_lt_one hd).mpr (by
        exact_mod_cast (show (2 : ℝ)*(L : ℝ) < 4*((L : ℝ)+1) by
          nlinarith [L.coe_nonneg]))
  refine ⟨T,ht,fun W => ?_⟩
  exact horizonPicard_existsUnique T (transformedDriftMap p) W L hL hc

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
