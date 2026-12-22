module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperGronwallExhaustion
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedSourcePathwiseUniqueness
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Bases
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                            
                                                                                  
                                                                                   
                                                                              
private theorem unstopped_source_noise_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) : I=ᵐ[μ]J := by
  have hXY := unstopped_source_physical_paths_equal_ae μ F W hW p v X R I Y S J hX hY
  apply continuous_path_ae_eq_of_eval_ae μ I J
  intro T
  have hRaw (n : ℕ) : unstoppedNoiseSum p X W T n=ᵐ[μ]unstoppedNoiseSum p Y W T n := by
    filter_upwards [hXY] with ω hω
    simp only [unstoppedNoiseSum,hω]
  have hI := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0) (hX.integralLimit T)
  have hJ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0) (hY.integralLimit T)
  have hI' := TendstoInMeasure.congr_left hRaw hI
  exact tendstoInMeasure_ae_unique hI' hJ

private theorem unstopped_source_regulator_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) : R=ᵐ[μ]S := by
  have hXY := unstopped_source_physical_paths_equal_ae μ F W hW p v X R I Y S J hX hY
  have hIJ := unstopped_source_noise_paths_equal_ae μ F W hW p v X R I Y S J hX hY
  filter_upwards [hXY,hIJ,hX.equation,hY.equation] with ω hxy hij hx hy
  apply ContinuousMap.ext
  intro t
  have h := hx t
  rw [hxy,hij] at h
  have k := hy t
  linarith [h,k]


/-! Exact approved v3 proposition bytes copied from PROPOSED_COMMANDS.json,
not a new public interface or a certification. All predecessors remain subject
to actual native/exact-type/dependency/axiom/kernel/independent checks. -/
private theorem generic_unstopped_source_pathwise_unique_exact_type :
∀ {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (W : Ω → ContinuousPath),
  IsFilteredBrownian μ F W →
  ∀ X R I Y S J : Ω → ContinuousPath,
  IsUnstoppedSourceSolution p v μ F W X R I → IsUnstoppedSourceSolution p v μ F W Y S J →
  X=ᵐ[μ]Y ∧ R=ᵐ[μ]S ∧ I=ᵐ[μ]J := by
  intro Ω inst p v μ instProb F W hW X R I Y S J hX hY
  exact ⟨unstopped_source_physical_paths_equal_ae μ F W hW p v X R I Y S J hX hY,
    unstopped_source_regulator_paths_equal_ae μ F W hW p v X R I Y S J hX hY,
    unstopped_source_noise_paths_equal_ae μ F W hW p v X R I Y S J hX hY⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
