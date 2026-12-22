module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.CoefficientRegularity
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Literal source projection and fixed-p bounds. Auxiliary private formulas only;
no SDE or Brownian model is defined. No uniform-in-p constant is asserted. -/
set_option autoImplicit false
open CurieWeiss.Physical Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private def sourceProjection (x : ℝ) : ℝ :=
  (projIcc (-1 : ℝ) 0 (by norm_num) x).val

private theorem sourceProjection_mem (x : ℝ) : sourceProjection x ∈ Icc (-1 : ℝ) 0 :=
  (projIcc (-1 : ℝ) 0 (by norm_num) x).property

private theorem sourceProjection_of_mem (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    sourceProjection x = x := by
  unfold sourceProjection
  rw [projIcc_of_mem _ hx]

private theorem sourceProjection_of_le_left (x : ℝ) (hx : x ≤ -1) :
    sourceProjection x = -1 := by
  unfold sourceProjection
  rw [projIcc_of_le_left _ hx]

private theorem sourceProjection_of_right_le (x : ℝ) (hx : 0 ≤ x) :
    sourceProjection x = 0 := by
  unfold sourceProjection
  rw [projIcc_of_right_le _ hx]

private theorem actual_projected_drift_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => CurieWeiss.exactDrift p.N (beta p) (sourceProjection x)) := by
  obtain ⟨C, hC⟩ := actual_drift_compact_lipschitz p
  refine ⟨C, ?_⟩
  have h := hC.to_restrict.comp (LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 0))
  simpa only [mul_one, Function.comp_def, Set.domRestrict, sourceProjection] using h

private theorem actual_projected_noise_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzWith C
      (fun x => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ))) := by
  obtain ⟨C, hC⟩ := actual_noise_compact_lipschitz p
  refine ⟨C, ?_⟩
  have h := hC.to_restrict.comp (LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 0))
  simpa only [mul_one, Function.comp_def, Set.domRestrict, sourceProjection] using h

private theorem actual_projected_noise_positive_lower (p : Parameters) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      c ≤ Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := actual_noise_compact_positive p
  exact ⟨c, hc, fun x => hbound _ (sourceProjection_mem x)⟩

private theorem actual_projected_drift_upper (p : Parameters) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      |CurieWeiss.exactDrift p.N (beta p) (sourceProjection x)| ≤ C := by
  obtain ⟨y, hy, hm⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 0)).exists_isMaxOn
    ⟨0, by norm_num⟩ (CurieWeiss.continuous_exactDrift p.N (beta p)).abs.continuousOn
  refine ⟨|CurieWeiss.exactDrift p.N (beta p) y| + 1, by positivity, ?_⟩
  intro x
  exact (hm (sourceProjection_mem x)).trans (by linarith)

private theorem actual_projected_noise_upper (p : Parameters) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)) ≤ C := by
  obtain ⟨y, hy, hm⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 0)).exists_isMaxOn
    ⟨0, by norm_num⟩ (actual_noise_contDiffOn p (1 : WithTop ℕ∞)).continuousOn
  refine ⟨Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ)) + 1,
    by positivity, ?_⟩
  intro x
  exact (hm (sourceProjection_mem x)).trans (by linarith)

private theorem actual_projected_drift_above_zero (p : Parameters) (x : ℝ) (hx : 0 ≤ x) :
    CurieWeiss.exactDrift p.N (beta p) (sourceProjection x) = 0 := by
  rw [sourceProjection_of_right_le x hx]
  exact actual_drift_zero p

private theorem actual_projected_noise_above_zero (p : Parameters) (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)) =
      Real.sqrt (2 * (1 + Real.tanh (beta p / (p.N : ℝ))) / (p.N : ℝ)) := by
  rw [sourceProjection_of_right_le x hx, actual_amplitude_zero p]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
