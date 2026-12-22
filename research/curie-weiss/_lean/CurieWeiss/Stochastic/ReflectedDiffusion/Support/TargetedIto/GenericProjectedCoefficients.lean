module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ProjectedCoefficients
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceTransportHelpers

/-! Exact whole-carrier projection bridge and fixed-parameter source
coefficient bounds. Constants are not asserted uniform in the parameters. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private theorem generic_projection_eq_sourceProjection (x : ℝ) :
    physicalProjection x=sourceProjection x := by
  by_cases hl : x≤-1
  · rw [sourceProjection_of_le_left x hl]
    unfold physicalProjection
    rw [min_eq_right (hl.trans (by norm_num)),max_eq_left hl]
  · by_cases hr : 0≤x
    · rw [sourceProjection_of_right_le x hr]
      unfold physicalProjection
      rw [min_eq_left hr]
      norm_num
    · have hx : x∈Icc (-1:ℝ) 0 := ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩
      rw [generic_physical_projection_agrees x hx,sourceProjection_of_mem x hx]

private theorem generic_source_drift_global_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0,LipschitzWith C (extendedDrift p) := by
  obtain ⟨C,hC⟩ := actual_projected_drift_lipschitz p
  have he : extendedDrift p=(fun x => CurieWeiss.exactDrift p.N (beta p) (sourceProjection x)) := by
    funext x
    exact congrArg (CurieWeiss.exactDrift p.N (beta p)) (generic_projection_eq_sourceProjection x)
  exact ⟨C,by rw [he];exact hC⟩

private theorem generic_source_sigma_global_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0,LipschitzWith C (extendedSigma p) := by
  obtain ⟨C,hC⟩ := actual_projected_noise_lipschitz p
  have he : extendedSigma p=(fun x => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x)/(p.N:ℝ))) := by
    funext x
    exact congrArg (fun y : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
      (generic_projection_eq_sourceProjection x)
  exact ⟨C,by rw [he];exact hC⟩

private theorem generic_source_sigma_global_positive_lower (p : Parameters) :
    ∃ c : ℝ,0<c ∧ ∀ x : ℝ,c≤extendedSigma p x := by
  obtain ⟨c,hc,hbound⟩ := actual_projected_noise_positive_lower p
  refine ⟨c,hc,?_⟩
  intro x
  simpa only [extendedSigma,generic_projection_eq_sourceProjection] using hbound x

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
