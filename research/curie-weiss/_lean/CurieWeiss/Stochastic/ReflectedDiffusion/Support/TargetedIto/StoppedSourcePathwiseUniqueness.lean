module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockMeanSquareUniqueness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourcePostHitConstancy
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Bases
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                             
                                                                              
private theorem firstZeroHit_le_of_common_clock_eq (X Y : ContinuousPath)
    (he : ∀ t : ℝ≥0,X (boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t)=
      Y (boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t)) :
    firstZeroHit X≤firstZeroHit Y := by
  by_cases hTop : firstZeroHit Y=∞
  · rw [hTop]
    exact le_top
  · obtain ⟨r,hr,hYr,hFirst⟩ := generic_firstZeroHit_attained Y hTop
    by_cases hLe : firstZeroHit X≤firstZeroHit Y
    · exact hLe
    · have hMin : min (firstZeroHit X) (firstZeroHit Y)=firstZeroHit Y :=
        min_eq_right (le_of_not_ge hLe)
      have hClock : boundedClock (min (firstZeroHit X) (firstZeroHit Y)) r=r := by
        rw [hMin,hr]
        simp [boundedClock]
      have hXY := he r
      rw [hClock] at hXY
      have hXr : X r=0 := hXY.trans hYr
      have hHit := (generic_firstZeroHit_le_iff X r).2 ⟨r,le_rfl,hXr⟩
      exact hHit.trans_eq hr.symm

private theorem firstZeroHit_eq_of_common_clock_eq (X Y : ContinuousPath)
    (he : ∀ t : ℝ≥0,X (boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t)=
      Y (boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t)) :
    firstZeroHit X=firstZeroHit Y := by
  apply le_antisymm (firstZeroHit_le_of_common_clock_eq X Y he)
  apply firstZeroHit_le_of_common_clock_eq Y X
  intro t
  rw [min_comm (firstZeroHit Y) (firstZeroHit X)]
  exact (he t).symm

private theorem original_paths_eq_of_common_clock_eq_and_absorption
    (X Y : ContinuousPath)
    (he : ∀ t : ℝ≥0,X (boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t)=
      Y (boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t))
    (hX : ∀ t : ℝ≥0,firstZeroHit X≤(t:ℝ≥0∞) → X t=0)
    (hY : ∀ t : ℝ≥0,firstZeroHit Y≤(t:ℝ≥0∞) → Y t=0) : X=Y := by
  have hHit := firstZeroHit_eq_of_common_clock_eq X Y he
  ext t
  by_cases ht : firstZeroHit X≤(t:ℝ≥0∞)
  · have htY : firstZeroHit Y≤(t:ℝ≥0∞) := hHit ▸ ht
    rw [hX t ht,hY t htY]
  · have htX : (t:ℝ≥0∞)≤firstZeroHit X := le_of_not_ge ht
    have hClock : boundedClock (min (firstZeroHit X) (firstZeroHit Y)) t=t := by
      rw [←hHit,min_self]
      exact boundedStopClock_before (firstZeroHit X) t htX
    simpa only [hClock] using he t

private theorem continuous_path_ae_eq_of_eval_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → ContinuousPath) (hEval : ∀ t : ℝ≥0,(fun ω => A ω t)=ᵐ[μ](fun ω => B ω t)) :
    A=ᵐ[μ]B := by
  have hCount : ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,
      A ω (TopologicalSpace.denseSeq ℝ≥0 n)=B ω (TopologicalSpace.denseSeq ℝ≥0 n) :=
    ae_all_iff.2 (fun n => hEval (TopologicalSpace.denseSeq ℝ≥0 n))
  filter_upwards [hCount] with ω hω
  apply ContinuousMap.ext
  intro t
  have h := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer (A ω).continuous (B ω).continuous (funext hω)
  exact congrFun h t

/-! Actual source consumers, no supplied equality/uniqueness premise. -/
private theorem stopped_source_original_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) : X=ᵐ[μ]Y := by
  filter_upwards [stopped_source_common_clock_paths_equal_ae μ F W hW p v X R I Y S J hX hY,
    hX.absorbed,hY.absorbed] with ω he hx hy
  exact original_paths_eq_of_common_clock_eq_and_absorption (X ω) (Y ω) he hx hy

private theorem stopped_source_noise_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) : I=ᵐ[μ]J := by
  have hXY := stopped_source_original_paths_equal_ae μ F W hW p v X R I Y S J hX hY
  apply continuous_path_ae_eq_of_eval_ae μ I J
  intro T
  have hRaw (n : ℕ) : stoppedNoiseSum p X W T n=ᵐ[μ]stoppedNoiseSum p Y W T n := by
    filter_upwards [hXY] with ω hω
    simp only [stoppedNoiseSum,hω]
  have hI := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0) (hX.integralLimit T)
  have hJ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0) (hY.integralLimit T)
  have hI' := TendstoInMeasure.congr_left hRaw hI
  exact tendstoInMeasure_ae_unique hI' hJ

private theorem stopped_source_regulator_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) : R=ᵐ[μ]S := by
  have hXY := stopped_source_original_paths_equal_ae μ F W hW p v X R I Y S J hX hY
  have hIJ := stopped_source_noise_paths_equal_ae μ F W hW p v X R I Y S J hX hY
  filter_upwards [hXY,hIJ,hX.equation,hY.equation] with ω hxy hij hx hy
  apply ContinuousMap.ext
  intro t
  have h := hx t
  rw [hxy,hij] at h
  have k := hy t
  linarith [h,k]

                                                                            
                                                                            
                                                                      
private theorem generic_stopped_source_pathwise_unique_exact_type :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (W : Ω → ContinuousPath),
    IsFilteredBrownian μ F W →
    ∀ X R I Y S J : Ω → ContinuousPath,
    IsStoppedSourceSolution p v μ F W X R I → IsStoppedSourceSolution p v μ F W Y S J →
    X=ᵐ[μ]Y ∧ R=ᵐ[μ]S ∧ I=ᵐ[μ]J := by
  intro Ω inst p v μ instProb F W hW X R I Y S J hX hY
  exact ⟨stopped_source_original_paths_equal_ae μ F W hW p v X R I Y S J hX hY,
    stopped_source_regulator_paths_equal_ae μ F W hW p v X R I Y S J hX hY,
    stopped_source_noise_paths_equal_ae μ F W hW p v X R I Y S J hX hY⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
