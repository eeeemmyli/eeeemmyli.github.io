module

public import CurieWeiss.Stochastic.CertifiedCloseout.Main.NearestSourceInitial
public import CurieWeiss.Stochastic.SourceDiffusion.Interface
public import CurieWeiss.Stochastic.CTMC.Certified.JumpMeanEqualsGreen
public import CurieWeiss.Stochastic.CTMC.Certified.HittingTimeIntegrable
public import CurieWeiss.Hybrid.Frozen.JointGreenComparison
public import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenQ24
public import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenQ25
public import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenEventualLowerBounds
public import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.PhysicalGreenBarrierComparison
public import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.QuarticPathExample
public import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.UniformGreenComparisonAndSmallSignal
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualStochasticCrossoverTransfer
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualGlobalSourceMFPTTransfer

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ActualMFPT
open CurieWeiss.Stochastic.SourceDiffusion
open CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section
@[expose] public section
public theorem stopped_q25 :
    ∃ C K0 : ℝ,0<C ∧ 1≤K0 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsStoppedSourceSolution p (nearestSourceInitial p i) μ F W X R I →
      K0≤K p →
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))/L p-(3/40:ℝ)|≤
        C*(p.delta+p.delta^4/L p+1/(K p*L p))) ∧
    ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
    (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
    (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (W X R I : ∀ n : ℕ,Ω n → ContinuousPath)
    (hW : ∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n))
    (hSol : ∀ n : ℕ,IsStoppedSourceSolution (p n)
      (nearestSourceInitial (p n) (i n))
      (μ n) (F n) (W n) (X n) (R n) (I n))
    (hδ : Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)))
    (hK : Tendsto (fun n => K (p n)) atTop atTop),
    let ratio : ℕ → ℝ := fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n));
    (Tendsto (fun n => L (p n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n => Real.log (ratio n)) atTop (𝓝 (0:ℝ)) ∧
      Tendsto ratio atTop (𝓝 (1:ℝ))) ∧
    (∀ ell : ℝ,0<ell → Tendsto (fun n => L (p n)) atTop (𝓝 ell) →
      Tendsto (fun n => Real.log (ratio n)) atTop (𝓝 ((3/40:ℝ)*ell)) ∧
      Tendsto ratio atTop (𝓝 (Real.exp ((3/40:ℝ)*ell)))) ∧
    (Tendsto (fun n => L (p n)) atTop atTop →
      Tendsto (fun n => Real.log (ratio n)/L (p n)) atTop (𝓝 (3/40:ℝ)) ∧
      Tendsto (fun n => Real.log (ratio n)) atTop atTop ∧
      Tendsto ratio atTop atTop) := by
  obtain ⟨C,K0,hC,hK0,hUniform,hSeq⟩ := CurieWeiss.Hybrid.Deterministic.green_q25
  refine ⟨C,K0,hC,hK0,?_,?_⟩
  · intro Ω inst μ instProb F W p i X R I hW hSol hLarge
    rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
      (generic_stopped_source_actual_first_hit_MFPT μ F W hW p i X R I hSol).2.2.2]
    exact hUniform p i hLarge
  · intro p i Ω inst μ instProb F W X R I hW hSol hδ hK
    simpa only [nearestSourceInitial,actualJumpMFPT,actualDiffusionMFPT] using
      actual_MFPT_three_crossover_regimes p i Ω μ F W X R I hW hSol hδ hK

end
end
end CurieWeiss.Stochastic.ActualMFPT
