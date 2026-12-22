module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceRandomClockL2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                       
                                                                            
                                  
private theorem generic_raw_stopped_dyadic_sub
    {Ω : Type*} (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞)
    (H K : Icc 0 T → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) :
    genericRawStoppedDyadicSum T n τ (fun q η => H q η-K q η) W ω=
      genericRawStoppedDyadicSum T n τ H W ω-
      genericRawStoppedDyadicSum T n τ K W ω := by
  unfold genericRawStoppedDyadicSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω
  · simp only [h,ite_true]
    ring
  · simp only [h,ite_false,zero_mul,sub_self]

private theorem generic_stopped_source_common_clock_integrand_data
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (p : Parameters) (v : SourceInitial)
    (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) :
    IsStoppingTime F (fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) ∧
    (∀ q : ℝ≥0,Measurable[F q] (fun ω =>
      extendedSigma p (X ω q)-extendedSigma p (Y ω q))) ∧
    (∀ ω : Ω,Continuous (fun q : ℝ≥0 =>
      extendedSigma p (X ω q)-extendedSigma p (Y ω q))) ∧
    ∃ C : ℝ,0<C ∧ ∀ (ω : Ω) (q : ℝ≥0),
      |extendedSigma p (X ω q)-extendedSigma p (Y ω q)|≤2*C := by
  refine ⟨(generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX),?_,?_,?_⟩
  · intro q
    exact ((generic_extendedSigma_continuous p).measurable.comp (hX.adaptedX q)).sub
      ((generic_extendedSigma_continuous p).measurable.comp (hY.adaptedX q))
  · intro ω
    exact ((generic_extendedSigma_continuous p).comp (X ω).continuous).sub
      ((generic_extendedSigma_continuous p).comp (Y ω).continuous)
  · obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
    refine ⟨C,hC,fun ω q => ?_⟩
    calc
      _ ≤ |extendedSigma p (X ω q)|+|extendedSigma p (Y ω q)| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          (abs_sub_le (extendedSigma p (X ω q)) (0:ℝ) (extendedSigma p (Y ω q)))
      _ ≤ C+C := add_le_add (hCB (X ω q)) (hCB (Y ω q))
      _ = 2*C := by ring

private theorem generic_stopped_source_common_clock_difference_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial)
    (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    MemLp (fun ω => I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T)) 2 μ ∧
    Tendsto (fun n => eLpNorm (fun ω : Ω =>
      genericRawStoppedDyadicSum T n θ
        (fun q η => extendedSigma p (X η q.val)-extendedSigma p (Y η q.val)) W ω-
      (I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T))) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hMaskX : (fun η => min (firstZeroHit (X η)) (θ η))=θ := by
    funext η
    exact min_eq_right (min_le_left _ _)
  have hMaskY : (fun η => min (firstZeroHit (Y η)) (θ η))=θ := by
    funext η
    exact min_eq_right (min_le_right _ _)
  have hLX := generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX θ hθ T
  have hLY := generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY θ hθ T
  refine ⟨hLX.1.sub hLY.1,?_⟩
  let eX (n : ℕ) (ω : Ω) : ℝ := genericRawStoppedDyadicSum T n θ
    (fun q η => extendedSigma p (X η q.val)) W ω-I ω (boundedClock (θ ω) T)
  let eY (n : ℕ) (ω : Ω) : ℝ := genericRawStoppedDyadicSum T n θ
    (fun q η => extendedSigma p (Y η q.val)) W ω-J ω (boundedClock (θ ω) T)
  have hx : Tendsto (fun n => eLpNorm (eX n) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [hMaskX] using hLX.2.2.2
  have hy : Tendsto (fun n => eLpNorm (eY n) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [hMaskY] using hLY.2.2.2
  have he (n : ℕ) : (fun ω : Ω => genericRawStoppedDyadicSum T n θ
      (fun q η => extendedSigma p (X η q.val)-extendedSigma p (Y η q.val)) W ω-
      (I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T)))=
      eX n-eY n := by
    funext ω
    rw [generic_raw_stopped_dyadic_sub]
    dsimp only [eX,eY,Pi.sub_apply]
    ring
  have hsum : Tendsto (fun n => eLpNorm (eX n) 2 μ+eLpNorm (eY n) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [add_zero] using hx.add hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) (fun n => ?_)
  rw [he]
  exact eLpNorm_sub_le (by norm_num : (1:ℝ≥0∞)≤2)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
