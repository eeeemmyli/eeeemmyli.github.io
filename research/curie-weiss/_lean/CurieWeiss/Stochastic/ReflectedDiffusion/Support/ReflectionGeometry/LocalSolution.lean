module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.DrivingDependence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Unique actual compact-horizon reflected solution chosen only after the
proved local existsUnique theorem; characterization and uniqueness land with
the definition. Measurability follows from genuine driving-path Lipschitz
control. This is not a global or adapted stochastic SDE construction. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def horizonSolution (T : ℝ≥0) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hT : 2*(L*T) < 1) (W : C(Icc 0 T, ℝ)) :
    C(Icc 0 T, ℝ) :=
  Classical.choose (horizonPicard_existsUnique T f W L hf hT)

private theorem horizonSolution_characterization (T : ℝ≥0) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hT : 2*(L*T) < 1) (W : C(Icc 0 T, ℝ)) :
    horizonPicard T f W (horizonSolution T f L hf hT W) = horizonSolution T f L hf hT W ∧
    ∀ Y : C(Icc 0 T, ℝ),
      horizonPicard T f W Y = Y ↔ Y = horizonSolution T f L hf hT W := by
  have h := Classical.choose_spec (horizonPicard_existsUnique T f W L hf hT)
  refine ⟨h.1, fun Y => ⟨fun hY => h.2 Y hY, ?_⟩⟩
  rintro rfl
  exact h.1

private theorem horizonSolution_lipschitz (T : ℝ≥0) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hT : 2*(L*T) < 1) :
    ∃ C : ℝ≥0, LipschitzWith C (horizonSolution T f L hf hT) := by
  have hTr : (2 : ℝ)*((L : ℝ)*(T : ℝ)) < 1 := by exact_mod_cast hT
  have hd : (0 : ℝ) < 1 - 2*(L : ℝ)*(T : ℝ) := by nlinarith
  refine ⟨⟨2/(1-2*(L : ℝ)*(T : ℝ)), (div_pos (by norm_num) hd).le⟩, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro W V
  have h := horizonPicard_fixed_driving_dist T f W V
    (horizonSolution T f L hf hT W) (horizonSolution T f L hf hT V) L hf hT
    (horizonSolution_characterization T f L hf hT W).1
    (horizonSolution_characterization T f L hf hT V).1
  change dist _ _ ≤ (2/(1-2*(L : ℝ)*(T : ℝ)))*dist W V
  calc
    _ ≤ ((2 : ℝ)*dist W V)/(1-2*(L : ℝ)*(T : ℝ)) := h
    _ = _ := by ring

private theorem horizonSolution_continuous (T : ℝ≥0) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hT : 2*(L*T) < 1) :
    Continuous (horizonSolution T f L hf hT) := by
  obtain ⟨C,hC⟩ := horizonSolution_lipschitz T f L hf hT
  exact hC.continuous

private theorem horizonSolution_measurable (T : ℝ≥0) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hT : 2*(L*T) < 1) :
    Measurable (horizonSolution T f L hf hT) :=
  (horizonSolution_continuous T f L hf hT).measurable

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
