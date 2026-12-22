module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Continuity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Compact-path source reflection obtained by exact restriction of the admitted
running-maximum formula. Its sup-norm estimate reuses the admitted bound;
no stochastic process, Picard solution or Brownian law is constructed here. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def horizonExtension (T : ℝ≥0) (Y : C(Icc 0 T, ℝ)) : C(ℝ≥0, ℝ) :=
  Y.comp ⟨projIcc 0 T zero_le, continuous_projIcc⟩

private theorem horizonExtension_apply (T : ℝ≥0) (Y : C(Icc 0 T, ℝ))
    (r : ℝ≥0) (hr : r ∈ Icc 0 T) : horizonExtension T Y r = Y ⟨r, hr⟩ := by
  change Y (projIcc 0 T zero_le r) = Y ⟨r,hr⟩
  rw [projIcc_of_mem _ hr]

private def horizonReflection (T : ℝ≥0) (Y : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) :=
  ⟨fun t => horizonExtension T Y t.val + regulator (horizonExtension T Y) t.val,
    ((horizonExtension T Y).continuous.add (regulator_continuous (horizonExtension T Y))).comp
      continuous_subtype_val⟩

private theorem horizonReflection_lipschitz (T : ℝ≥0) : LipschitzWith 2 (horizonReflection T) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist (horizonExtension T Y t.val + regulator (horizonExtension T Y) t.val)
    (horizonExtension T Z t.val + regulator (horizonExtension T Z) t.val) ≤ _
  rw [Real.dist_eq]
  apply reflection_uniform_lipschitz (horizonExtension T Y) (horizonExtension T Z) t.val
    (dist Y Z) dist_nonneg
  intro r hr
  have hrT : r ∈ Icc 0 T := ⟨zero_le, hr.2.trans t.property.2⟩
  rw [horizonExtension_apply T Y r hrT, horizonExtension_apply T Z r hrT]
  simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := Y) (g := Z) ⟨r,hrT⟩)

private theorem horizonReflection_barrier (T : ℝ≥0) (Y : C(Icc 0 T, ℝ))
    (t : Icc 0 T) : -1 ≤ horizonReflection T Y t :=
  reflected_barrier (horizonExtension T Y) t.val

private theorem horizonReflection_initial (T : ℝ≥0) (Y : C(Icc 0 T, ℝ))
    (hY : -1 ≤ Y ⟨0, by simp⟩) : horizonReflection T Y ⟨0, by simp⟩ = Y ⟨0,by simp⟩ := by
  have hE : -1 ≤ horizonExtension T Y 0 := by
    rwa [horizonExtension_apply T Y 0 (by simp)]
  change horizonExtension T Y 0 + regulator (horizonExtension T Y) 0 = _
  rw [regulator_zero _ hE, add_zero, horizonExtension_apply T Y 0 (by simp)]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
