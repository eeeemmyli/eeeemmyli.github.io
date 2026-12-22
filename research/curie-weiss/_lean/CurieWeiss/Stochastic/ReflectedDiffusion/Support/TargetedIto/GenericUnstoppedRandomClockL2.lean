module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedRandomClockInMeasure
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedTerminalL2Existence
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                              
                                                                   
                                                                             
                                                                                 
private theorem generic_unstopped_source_random_clock_L2_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) (T : ℝ≥0) :
    MemLp (fun ω : Ω => I ω (boundedClock (θ ω) T)) 2 μ ∧
    Integrable (fun ω : Ω => I ω (boundedClock (θ ω) T)) μ ∧
    (∫ ω : Ω,I ω (boundedClock (θ ω) T) ∂μ)=0 ∧
    Tendsto (fun n => eLpNorm (fun ω : Ω => genericRawStoppedDyadicSum T n
      (fun η => min ((∞:ℝ≥0∞)) (θ η))
      (fun q η => extendedSigma p (X η q.val)) W ω-I ω (boundedClock (θ ω) T)) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
  let τ (ω : Ω) : ℝ≥0∞ := min ((∞:ℝ≥0∞)) (θ ω)
  let H (q : ℝ≥0) (ω : Ω) : ℝ := extendedSigma p (X ω q)
  let raw (n : ℕ) := genericRawStoppedDyadicSum T n τ (fun q η => H q.val η) W
  let J (ω : Ω) : ℝ := I ω (boundedClock (θ ω) T)
  have hτ : IsStoppingTime F τ :=
    (generic_infinite_clock_isStoppingTime F).min hθ
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  have hHN (q : ℝ≥0) : Measurable[F q] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q)
  have hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun q : Icc 0 T => H q.val ω) :=
    Filter.Eventually.of_forall (fun ω =>
      ((generic_extendedSigma_continuous p).comp (X ω).continuous).comp continuous_subtype_val)
  have hB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤C :=
    Filter.Eventually.of_forall (fun ω q => hCB (X ω q))
  have hHL2 (q : Icc 0 T) : MemLp (H q.val) 2 μ := by
    apply MemLp.of_bound ((hHN q.val).mono (F.le q.val) le_rfl).aestronglyMeasurable C
    filter_upwards [hB] with ω hω
    simpa only [Real.norm_eq_abs] using hω q.val
  have hSn (n : ℕ) : MemLp (raw n) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ (fun q η => H q.val η)
      (fun q => hHN q.val) hHL2).1
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hSn n).toLp (raw n)
  obtain ⟨Z,hZ,hUnique⟩ := generic_raw_stopped_terminal_L2_existsUnique μ F W hW T τ hτ H hHN hc C hC.le hB
  have hZR : TendstoInMeasure μ raw atTop Z :=
    TendstoInMeasure.congr_left (fun n => (hSn n).coeFn_toLp) (tendstoInMeasure_of_tendsto_Lp hZ)
  have hJ := generic_unstopped_source_random_clock_raw_inmeasure μ F W hW p v X R I hSol θ hθ T
  have hAE : (fun ω : Ω => Z ω)=ᵐ[μ]J := tendstoInMeasure_ae_unique hZR hJ
  have hJL2 : MemLp J 2 μ := (Lp.memLp Z).ae_eq hAE
  refine ⟨hJL2,hJL2.integrable (by norm_num),?_,?_⟩
  · have hE := (generic_L2_expectation_continuous μ).continuousAt.tendsto.comp hZ
    have hEn (n : ℕ) : (∫ ω : Ω,Sn n ω ∂μ)=0 := by
      rw [integral_congr_ae (hSn n).coeFn_toLp]
      exact (generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ (fun q η => H q.val η)
        (fun q => hHN q.val) hHL2).2.1
    have hZero : Tendsto (fun n : ℕ => ∫ ω : Ω,Sn n ω ∂μ) atTop (𝓝 (0:ℝ)) := by
      simpa only [hEn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    have hMean : (∫ ω : Ω,Z ω ∂μ)=0 := tendsto_nhds_unique hE hZero
    rw [←integral_congr_ae hAE]
    exact hMean
  · have hn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Sn Z).mp hZ
    change Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω => Sn n ω-Z ω) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) at hn
    have he (n : ℕ) : eLpNorm (fun ω : Ω => Sn n ω-Z ω) 2 μ=
        eLpNorm (fun ω : Ω => raw n ω-J ω) 2 μ :=
      eLpNorm_congr_ae ((hSn n).coeFn_toLp.sub hAE)
    simpa only [he] using hn

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
