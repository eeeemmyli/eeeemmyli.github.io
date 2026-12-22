module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedRandomClockL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceCommonClockDifference
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                              
                                                                               
private theorem generic_unstopped_source_pair_integrand_data
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (p : Parameters) (v : SourceInitial)
    (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) :
    (∀ q : ℝ≥0,Measurable[F q] (fun ω => extendedSigma p (X ω q)-extendedSigma p (Y ω q))) ∧
    (∀ ω : Ω,Continuous (fun q : ℝ≥0 => extendedSigma p (X ω q)-extendedSigma p (Y ω q))) ∧
    ∃ C : ℝ,0<C ∧ ∀ (ω : Ω) (q : ℝ≥0),
      |extendedSigma p (X ω q)-extendedSigma p (Y ω q)|≤2*C := by
  refine ⟨?_,?_,?_⟩
  · intro q
    exact ((generic_extendedSigma_continuous p).measurable.comp (hX.adaptedX q)).sub
      ((generic_extendedSigma_continuous p).measurable.comp (hY.adaptedX q))
  · intro ω
    exact ((generic_extendedSigma_continuous p).comp (X ω).continuous).sub
      ((generic_extendedSigma_continuous p).comp (Y ω).continuous)
  · obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
    refine ⟨C,hC,fun ω q => ?_⟩
    exact (abs_sub _ _).trans (by linarith [hCB (X ω q),hCB (Y ω q)])

private theorem generic_unstopped_source_pair_clock_difference_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) (T : ℝ≥0) :
    MemLp (fun ω => I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T)) 2 μ ∧
    Tendsto (fun n => eLpNorm (fun ω : Ω => genericRawStoppedDyadicSum T n θ
      (fun q η => extendedSigma p (X η q.val)-extendedSigma p (Y η q.val)) W ω-
      (I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T))) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
  have hLX := generic_unstopped_source_random_clock_L2_mean μ F W hW p v X R I hX θ hθ T
  have hLY := generic_unstopped_source_random_clock_L2_mean μ F W hW p v Y S J hY θ hθ T
  refine ⟨hLX.1.sub hLY.1,?_⟩
  let eX (n : ℕ) (ω : Ω) := genericRawStoppedDyadicSum T n θ
    (fun q η => extendedSigma p (X η q.val)) W ω-I ω (boundedClock (θ ω) T)
  let eY (n : ℕ) (ω : Ω) := genericRawStoppedDyadicSum T n θ
    (fun q η => extendedSigma p (Y η q.val)) W ω-J ω (boundedClock (θ ω) T)
  have hMask : (fun ω : Ω => min (∞ : ℝ≥0∞) (θ ω)) = θ :=
    funext (fun _ => min_eq_right le_top)
  have hx : Tendsto (fun n => eLpNorm (eX n) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [hMask, eX] using hLX.2.2.2
  have hy : Tendsto (fun n => eLpNorm (eY n) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [hMask, eY] using hLY.2.2.2
  have he (n : ℕ) : (fun ω : Ω => genericRawStoppedDyadicSum T n θ
      (fun q η => extendedSigma p (X η q.val)-extendedSigma p (Y η q.val)) W ω-
      (I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T)))=eX n-eY n := by
    funext ω
    rw [generic_raw_stopped_dyadic_sub]
    dsimp only [eX,eY,Pi.sub_apply]
    ring
  have hsum : Tendsto (fun n => eLpNorm (eX n) 2 μ+eLpNorm (eY n) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [add_zero] using hx.add hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) (fun n => ?_)
  rw [he]
  exact eLpNorm_sub_le (by norm_num : (1:ℝ≥0∞)≤2)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
