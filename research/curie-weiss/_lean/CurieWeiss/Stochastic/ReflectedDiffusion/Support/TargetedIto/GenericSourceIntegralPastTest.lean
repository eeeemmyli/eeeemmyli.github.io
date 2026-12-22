module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceAllTimeCutoffIdentification
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedPastTest
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                              
                                                                                
private theorem generic_L2_past_test_expectation_continuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ℝ) (hA : MemLp A 2 μ) :
    Continuous (fun Z : Lp ℝ 2 μ => ∫ ω : Ω,A ω*Z ω ∂μ) := by
  let ALp : Lp ℝ 2 μ := hA.toLp A
  have he (Z : Lp ℝ 2 μ) : (∫ ω : Ω,A ω*Z ω ∂μ)=inner ℝ Z ALp := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp] with ω hω
    change A ω*Z ω=inner ℝ (Z ω) ((hA.toLp A) ω)
    rw [hω,Real.inner_apply]
    ring
  rw [show (fun Z : Lp ℝ 2 μ => ∫ ω : Ω,A ω*Z ω ∂μ)=
    (fun Z => inner ℝ Z ALp) from funext he]
  exact continuous_id.inner continuous_const

private theorem generic_stopped_solution_integral_past_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (s T : ℝ≥0) (hst : s≤T)
    (A : Ω → ℝ) (hAN : Measurable[F s] A)
    (D : ℝ) (hD : 0≤D) (hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤D) :
    Integrable (fun ω : Ω => A ω*(I ω T-I ω s)) μ ∧
      (∫ ω : Ω,A ω*(I ω T-I ω s) ∂μ)=0 := by
  let τ (ω : Ω) : ℝ≥0∞ := firstZeroHit (X ω)
  let H (q : Icc 0 T) (ω : Ω) : ℝ := extendedSigma p (X ω q.val)
  let f (n : ℕ) := genericRawStoppedDyadicSum T n τ H W
  let g (n : ℕ) := genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W
  have hτ : IsStoppingTime F τ := generic_firstZeroHit_isStoppingTime F X hSol.adaptedX
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  have hHN (q : Icc 0 T) : Measurable[F q.val] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q.val)
  have hB : ∀ᵐ ω : Ω ∂μ,∀ q : Icc 0 T,|H q ω|≤C :=
    Filter.Eventually.of_forall (fun ω q => hCB (X ω q.val))
  have hHL2 (q : Icc 0 T) : MemLp (H q) 2 μ := by
    apply MemLp.of_bound ((hHN q).mono (F.le q.val) le_rfl).aestronglyMeasurable C
    filter_upwards [hB] with ω hω
    simpa only [Real.norm_eq_abs] using hω q
  have hfL2 (n : ℕ) : MemLp (f n) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ H hHN hHL2).1
  have hgL2 (n : ℕ) : MemLp (g n) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n _ (hτ.min_const s) H hHN hHL2).1
  have hf : Tendsto (fun n => eLpNorm (fun ω : Ω => f n ω-I ω T) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
    have he (n : ℕ) : f n=stoppedNoiseSum p X W T n := by
      funext ω
      exact generic_raw_stopped_source_sum_eq p X W T n ω
    simpa only [he] using hSol.integralLimit T
  have hg : Tendsto (fun n => eLpNorm (fun ω : Ω => g n ω-I ω s) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) :=
    generic_stopped_solution_all_time_cutoff_L2_identification μ F W hW p v X R I hSol T s hst
  have hdiff := generic_L2_difference_convergence μ f g (fun ω => I ω T) (fun ω => I ω s) hf hg
  have hTarget : MemLp (fun ω : Ω => I ω T-I ω s) 2 μ :=
    (generic_stopped_solution_integral_L2_mean μ F W hW p v X R I hSol T).1.sub
      (generic_stopped_solution_integral_L2_mean μ F W hW p v X R I hSol s).1
  have hDn (n : ℕ) : MemLp (fun ω : Ω => f n ω-g n ω) 2 μ := (hfL2 n).sub (hgL2 n)
  have hAM : MemLp A 2 μ := MemLp.of_bound
    ((hAN.mono (F.le s) le_rfl).aestronglyMeasurable) D
    (by simpa only [Real.norm_eq_abs] using hAB)
  refine ⟨hAM.integrable_mul hTarget,?_⟩
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hDn n).toLp (fun ω => f n ω-g n ω)
  let Z : Lp ℝ 2 μ := hTarget.toLp (fun ω => I ω T-I ω s)
  have he (n : ℕ) : eLpNorm (fun ω : Ω => Sn n ω-(I ω T-I ω s)) 2 μ=
      eLpNorm (fun ω : Ω => (f n ω-g n ω)-(I ω T-I ω s)) 2 μ :=
    eLpNorm_congr_ae ((hDn n).coeFn_toLp.sub Filter.EventuallyEq.rfl)
  have hL : Tendsto Sn atTop (𝓝 Z) := by
    apply Lp.tendsto_Lp_of_tendsto_eLpNorm (fun ω => I ω T-I ω s) hTarget
    change Tendsto (fun n => eLpNorm (fun ω : Ω => Sn n ω-(I ω T-I ω s)) 2 μ) atTop (𝓝 (0:ℝ≥0∞))
    simpa only [he] using hdiff
  have hE := (generic_L2_past_test_expectation_continuous μ A hAM).continuousAt.tendsto.comp hL
  have hEn (n : ℕ) : (∫ ω : Ω,A ω*Sn n ω ∂μ)=0 := by
    have heq : (fun ω : Ω => A ω*Sn n ω)=ᵐ[μ](fun ω => A ω*(f n ω-g n ω)) := by
      filter_upwards [(hDn n).coeFn_toLp] with ω hω
      rw [hω]
    rw [integral_congr_ae heq]
    exact generic_raw_stopped_finite_past_test μ F W hW T s n τ hτ H hHN C hC.le hB A hAN D hD hAB
  have hZero : Tendsto (fun n : ℕ => ∫ ω : Ω,A ω*Sn n ω ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [hEn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hMean : (∫ ω : Ω,A ω*Z ω ∂μ)=0 := tendsto_nhds_unique hE hZero
  rw [←hMean]
  apply integral_congr_ae
  filter_upwards [hTarget.coeFn_toLp] with ω hω
  rw [hω]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
