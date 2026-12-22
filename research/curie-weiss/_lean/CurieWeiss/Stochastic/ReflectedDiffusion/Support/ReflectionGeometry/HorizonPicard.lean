module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.DriftPrimitive
import Mathlib.Topology.MetricSpace.Contracting

/-! Source reflection of the actual finite-horizon drift integral.
The local small-time condition is internal contraction geometry and is not
an additional assumption on the manuscript stochastic model. -/
set_option autoImplicit false
open Set Function
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def horizonPicard (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W : C(Icc 0 T, ℝ)) (Y : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) :=
  horizonReflection T (W + horizonPrimitive T f Y)

private theorem horizonPicard_lipschitz (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W : C(Icc 0 T, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) :
    LipschitzWith (2*(L*T)) (horizonPicard T f W) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  calc
    _ ≤ (2 : ℝ) * dist (W + horizonPrimitive T f Y) (W + horizonPrimitive T f Z) :=
      (horizonReflection_lipschitz T).dist_le_mul _ _
    _ = (2 : ℝ)*dist (horizonPrimitive T f Y) (horizonPrimitive T f Z) := by
      rw [dist_add_left]
    _ ≤ (2 : ℝ)*((L*T : ℝ≥0) : ℝ)*dist Y Z := by
      have h := (horizonPrimitive_lipschitz T f L hf).dist_le_mul Y Z
      nlinarith
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]

private theorem horizonPicard_existsUnique (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W : C(Icc 0 T, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f)
    (hT : 2*(L*T) < 1) :
    ∃! Y : C(Icc 0 T, ℝ), horizonPicard T f W Y = Y := by
  have hc : ContractingWith (2*(L*T)) (horizonPicard T f W) :=
    ⟨hT, horizonPicard_lipschitz T f W L hf⟩
  refine ⟨hc.fixedPoint (horizonPicard T f W), hc.fixedPoint_isFixedPt, ?_⟩
  intro Y hY
  exact hc.fixedPoint_unique hY

private theorem horizonPicard_fixed_barrier (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W Y : C(Icc 0 T, ℝ)) (hY : horizonPicard T f W Y = Y) (t : Icc 0 T) :
    -1 ≤ Y t := by
  rw [← hY]
  exact horizonReflection_barrier T (W + horizonPrimitive T f Y) t

private theorem horizonPicard_fixed_initial (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W Y : C(Icc 0 T, ℝ)) (hY : horizonPicard T f W Y = Y)
    (hW : -1 ≤ W ⟨0, by simp⟩) : Y ⟨0, by simp⟩ = W ⟨0, by simp⟩ := by
  have hi : -1 ≤ (W + horizonPrimitive T f Y) ⟨0, by simp⟩ := by
    simpa only [ContinuousMap.add_apply, horizonPrimitive_initial, add_zero] using hW
  have h := horizonReflection_initial T (W + horizonPrimitive T f Y) hi
  change horizonPicard T f W Y ⟨0, by simp⟩ = _ at h
  rw [hY] at h
  simpa only [ContinuousMap.add_apply, horizonPrimitive_initial, add_zero] using h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
