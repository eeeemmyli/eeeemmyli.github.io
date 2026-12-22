module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.FiniteHorizon
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual compact-horizon drift primitive. The deterministic Lipschitz premise
is infrastructure for the already admitted source drift, not a stochastic
existence assumption. The cost is L*T, including T=0. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def horizonPrimitive (T : ℝ≥0) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) :=
  ⟨fun t => ∫ r in (0 : ℝ)..(t.val : ℝ), f (horizonExtension T Y (Real.toNNReal r)),
    (intervalIntegral.differentiable_integral_of_continuous
      (f.continuous.comp ((horizonExtension T Y).continuous.comp
        continuous_real_toNNReal))).continuous.comp
      (NNReal.continuous_coe.comp continuous_subtype_val)⟩

private theorem horizonPrimitive_initial (T : ℝ≥0) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 T, ℝ)) : horizonPrimitive T f Y ⟨0, by simp⟩ = 0 := by
  simp [horizonPrimitive]

private theorem horizonPrimitive_lipschitz (T : ℝ≥0) (f : C(ℝ, ℝ))
    (L : ℝ≥0) (hf : LipschitzWith L f) :
    LipschitzWith (L*T) (horizonPrimitive T f) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist (∫ r in (0 : ℝ)..(t.val : ℝ), f (horizonExtension T Y (Real.toNNReal r)))
    (∫ r in (0 : ℝ)..(t.val : ℝ), f (horizonExtension T Z (Real.toNNReal r))) ≤ _
  have hY : IntervalIntegrable (fun r : ℝ => f (horizonExtension T Y (Real.toNNReal r)))
      volume 0 (t.val : ℝ) :=
    (f.continuous.comp ((horizonExtension T Y).continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hZ : IntervalIntegrable (fun r : ℝ => f (horizonExtension T Z (Real.toNNReal r)))
      volume 0 (t.val : ℝ) :=
    (f.continuous.comp ((horizonExtension T Z).continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hY hZ]
  have hb : ∀ r : ℝ, ‖f (horizonExtension T Y (Real.toNNReal r)) -
      f (horizonExtension T Z (Real.toNNReal r))‖ ≤ (L : ℝ)*dist Y Z := by
    intro r
    rw [← dist_eq_norm]
    apply hf.dist_le_mul_of_le
    exact ContinuousMap.dist_apply_le_dist (f := Y) (g := Z)
      (projIcc 0 T zero_le (Real.toNNReal r))
  calc
    _ ≤ ((L : ℝ)*dist Y Z)*|(t.val : ℝ)-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hb r)
    _ = (L : ℝ)*(t.val : ℝ)*dist Y Z := by
      rw [sub_zero, abs_of_nonneg t.val.coe_nonneg]
      ring
    _ ≤ (↑(L*T) : ℝ)*dist Y Z := by
      rw [NNReal.coe_mul]
      gcongr
      exact_mod_cast t.property.2

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
