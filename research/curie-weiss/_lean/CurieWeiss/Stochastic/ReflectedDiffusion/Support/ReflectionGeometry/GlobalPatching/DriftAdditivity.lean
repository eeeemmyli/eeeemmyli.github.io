module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.DriftPrimitive

/-! Exact drift-integral time splitting with the NNReal physical clock.
This is the analytic additivity needed alongside actual regulator restart;
it makes no assumption of an extended reflected equation. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem drift_integral_split (f : C(ℝ, ℝ)) (Z : C(ℝ≥0, ℝ)) (s t : ℝ≥0) :
    (∫ r in (0 : ℝ)..((s+t : ℝ≥0) : ℝ), f (Z (Real.toNNReal r))) =
      (∫ r in (0 : ℝ)..(s : ℝ), f (Z (Real.toNNReal r))) +
      (∫ r in (0 : ℝ)..(t : ℝ), f (Z (s+Real.toNNReal r))) := by
  let g : ℝ → ℝ := fun r => f (Z (Real.toNNReal r))
  have hg : Continuous g := f.continuous.comp (Z.continuous.comp continuous_real_toNNReal)
  have hi : IntervalIntegrable g volume 0 (s : ℝ) := hg.intervalIntegrable _ _
  have hj : IntervalIntegrable g volume (s : ℝ) ((s : ℝ)+(t : ℝ)) := hg.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi hj
  have hshift : (∫ r in (s : ℝ)..((s : ℝ)+(t : ℝ)), g r) =
      ∫ r in (0 : ℝ)..(t : ℝ), f (Z (s+Real.toNNReal r)) := by
    calc
      _ = ∫ r in (0 : ℝ)..(t : ℝ), g ((s : ℝ)+r) := by
        rw [intervalIntegral.integral_comp_add_left]
        simp only [add_zero]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro r hr
        have hr0 : 0 ≤ r := (by
          simpa only [uIcc_of_le t.coe_nonneg] using hr : r ∈ Icc (0 : ℝ) (t : ℝ)).1
        have he : Real.toNNReal ((s : ℝ)+r) = s+Real.toNNReal r := by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_add s.coe_nonneg hr0
        change f (Z (Real.toNNReal ((s : ℝ)+r))) = f (Z (s+Real.toNNReal r))
        rw [he]
  change (∫ r in (0 : ℝ)..((s : ℝ)+(t : ℝ)), g r) = _
  rw [← hsplit,hshift]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
