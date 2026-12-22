module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceRandomClockL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedContinuousAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceIntegralPastTest
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedPastTest
import Mathlib.Probability.Martingale.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                            
                                                                            
                                        
private theorem generic_stopped_solution_random_clock_integral_past_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ)
    (s T : ℝ≥0) (hst : s≤T)
    (A : Ω → ℝ) (hAN : Measurable[F s] A)
    (D : ℝ) (hD : 0≤D) (hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤D) :
    Integrable (fun ω : Ω => A ω*(I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s))) μ ∧
      (∫ ω : Ω,A ω*(I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s)) ∂μ)=0 := by
  let τ (ω : Ω) : ℝ≥0∞ := min (firstZeroHit (X ω)) (θ ω)
  let H (q : Icc 0 T) (ω : Ω) : ℝ := extendedSigma p (X ω q.val)
  let f (n : ℕ) := genericRawStoppedDyadicSum T n τ H W
  let g (n : ℕ) := genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W
  have hτ : IsStoppingTime F τ :=
    (generic_firstZeroHit_isStoppingTime F X hSol.adaptedX).min hθ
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
  have hf : Tendsto (fun n => eLpNorm (fun ω : Ω => f n ω-I ω (boundedClock (θ ω) T)) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol θ hθ T).2.2.2
  have hclock (ω : Ω) : boundedClock (min (θ ω) (s:ℝ≥0∞)) T=boundedClock (θ ω) s := by
    unfold boundedClock
    congr 1
    rw [min_left_comm,min_eq_right (show (s:ℝ≥0∞)≤(T:ℝ≥0∞) by exact_mod_cast hst)]
    exact min_comm _ _
  have hmask (ω : Ω) : min (firstZeroHit (X ω)) (min (θ ω) (s:ℝ≥0∞))=
      min (τ ω) (s:ℝ≥0∞) := (min_assoc _ _ _).symm
  have hg : Tendsto (fun n => eLpNorm (fun ω : Ω => g n ω-I ω (boundedClock (θ ω) s)) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
    have h := (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol
      (fun η => min (θ η) (s:ℝ≥0∞)) (hθ.min_const s) T).2.2.2
    simpa only [hmask,hclock] using h
  have hdiff := generic_L2_difference_convergence μ f g (fun ω => I ω (boundedClock (θ ω) T)) (fun ω => I ω (boundedClock (θ ω) s)) hf hg
  have hTarget : MemLp (fun ω : Ω => I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s)) 2 μ :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol θ hθ T).1.sub
      (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol θ hθ s).1
  have hDn (n : ℕ) : MemLp (fun ω : Ω => f n ω-g n ω) 2 μ := (hfL2 n).sub (hgL2 n)
  have hAM : MemLp A 2 μ := MemLp.of_bound
    ((hAN.mono (F.le s) le_rfl).aestronglyMeasurable) D
    (by simpa only [Real.norm_eq_abs] using hAB)
  refine ⟨hAM.integrable_mul hTarget,?_⟩
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hDn n).toLp (fun ω => f n ω-g n ω)
  let Z : Lp ℝ 2 μ := hTarget.toLp (fun ω => I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s))
  have he (n : ℕ) : eLpNorm (fun ω : Ω => Sn n ω-(I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s))) 2 μ=
      eLpNorm (fun ω : Ω => (f n ω-g n ω)-(I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s))) 2 μ :=
    eLpNorm_congr_ae ((hDn n).coeFn_toLp.sub Filter.EventuallyEq.rfl)
  have hL : Tendsto Sn atTop (𝓝 Z) := by
    apply Lp.tendsto_Lp_of_tendsto_eLpNorm (fun ω => I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s)) hTarget
    change Tendsto (fun n => eLpNorm (fun ω : Ω => Sn n ω-(I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s))) 2 μ) atTop (𝓝 (0:ℝ≥0∞))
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

private theorem generic_stopped_solution_random_clock_integral_martingale
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) :
    Martingale (fun t : ℝ≥0 => fun ω : Ω => I ω (boundedClock (θ ω) t)) F μ := by
  have hIN (t : ℝ≥0) : Measurable[F t] (fun ω : Ω => I ω (boundedClock (θ ω) t)) :=
    (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hSol θ hθ t).2.2
  refine ⟨fun t => (hIN t).stronglyMeasurable,?_⟩
  intro s T hst
  have hT := (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol θ hθ T).2.1
  have hs := (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol θ hθ s).2.1
  have hSets : ∀ U : Set Ω,MeasurableSet[F s] U → μ U<∞ →
      (∫ ω in U,I ω (boundedClock (θ ω) s) ∂μ)=(∫ ω in U,I ω (boundedClock (θ ω) T) ∂μ) := by
    intro U hU hFin
    let A : Ω → ℝ := U.indicator (fun _ => (1:ℝ))
    have hAN : Measurable[F s] A := measurable_const.indicator hU
    have hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤1 := by
      apply Filter.Eventually.of_forall
      intro ω
      dsimp only [A]
      by_cases hω : ω∈U <;> simp [hω]
    have hPast := (generic_stopped_solution_random_clock_integral_past_test μ F W hW p v X R I hSol
      θ hθ s T hst A hAN 1 (by norm_num) hAB).2
    have hEq : (fun ω : Ω => A ω*(I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s)))=
        U.indicator (fun ω => I ω (boundedClock (θ ω) T)-I ω (boundedClock (θ ω) s)) := by
      funext ω
      by_cases hω : ω∈U <;> simp [A,hω]
    rw [hEq,integral_indicator ((F.le s) U hU),integral_sub hT.integrableOn hs.integrableOn] at hPast
    linarith [hPast]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hT
    (fun U hU hFin => hs.integrableOn) hSets
    (hIN s).stronglyMeasurable.aestronglyMeasurable).symm


private theorem generic_stopped_source_common_clock_noise_martingale
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    Martingale (fun t : ℝ≥0 => fun ω : Ω =>
      I ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) t)) F μ := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  exact (generic_stopped_solution_random_clock_integral_martingale μ F W hW p v X R I hX θ hθ).sub
    (generic_stopped_solution_random_clock_integral_martingale μ F W hW p v Y S J hY θ hθ)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
