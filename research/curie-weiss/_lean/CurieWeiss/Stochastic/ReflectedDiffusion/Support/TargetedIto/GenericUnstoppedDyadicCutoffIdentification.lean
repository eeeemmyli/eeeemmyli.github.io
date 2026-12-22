module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicFractionMomentConvergence
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericMeanSquareToL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedIntegralConsequences
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                       
                                                                 
                                                                              
                                                                            
private theorem generic_unstopped_solution_dyadic_cutoff_L2_identification
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I)
    (T : ℝ≥0) (hT : 0<T) (k r : ℕ) (hk : k≤2^r) :
    let S : ℝ≥0 := (k:ℝ≥0)*dyadicStepWidth T r;
    Tendsto (fun n => eLpNorm (fun ω : Ω =>
      genericRawStoppedDyadicSum T (n+r)
        (fun η => min ((∞:ℝ≥0∞)) (S:ℝ≥0∞))
        (fun q η => extendedSigma p (X η q.val)) W ω-I ω S) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
  dsimp only
  let S : ℝ≥0 := (k:ℝ≥0)*dyadicStepWidth T r
  let τ (ω : Ω) : ℝ≥0∞ := (∞:ℝ≥0∞)
  let H (q : ℝ≥0) (ω : Ω) : ℝ := extendedSigma p (X ω q)
  let f (n : ℕ) (ω : Ω) : ℝ := genericRawStoppedDyadicSum T (n+r)
    (fun η => min (τ η) (S:ℝ≥0∞)) (fun q η => H q.val η) W ω
  let g (n : ℕ) (ω : Ω) : ℝ := genericRawStoppedDyadicSum S n τ (fun q η => H q.val η) W ω
  have hτ : IsStoppingTime F τ := generic_infinite_clock_isStoppingTime F
  have hHN (q : ℝ≥0) : Measurable[F q] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q)
  have hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun q : Icc 0 T => H q.val ω) := by
    apply Filter.Eventually.of_forall
    intro ω
    exact ((generic_extendedSigma_continuous p).comp (X ω).continuous).comp continuous_subtype_val
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  have hB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤C :=
    Filter.Eventually.of_forall (fun ω q => hCB (X ω q))
  have hD := generic_dyadic_fraction_raw_difference_moment_tendsto_zero
    μ F W hW T hT k r hk τ hτ H hHN hc C hC.le hB
  have hg : Tendsto (fun n => eLpNorm (fun ω : Ω => g n ω-I ω S) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
    have he (n : ℕ) : g n=unstoppedNoiseSum p X W S n := by
      funext ω
      exact generic_raw_unstopped_source_sum_eq p X W S n ω
    change Tendsto (fun n => eLpNorm (fun ω : Ω => g n ω-I ω S) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞))
    simpa only [he] using hSol.integralLimit S
  exact generic_mean_square_difference_transfers_L2_limit μ f g (fun ω => I ω S) hD.1 hD.2 hg

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
