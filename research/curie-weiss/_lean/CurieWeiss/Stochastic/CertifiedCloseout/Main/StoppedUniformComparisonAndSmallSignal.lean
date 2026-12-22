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
public theorem stopped_uniform_comparison_and_small_signal :
    ∃ C c K0 : ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsStoppedSourceSolution p (nearestSourceInitial p i) μ F W X R I →
      K0≤K p →
      0<(∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val) ∧ 0<(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-
        (p.N:ℝ)*(wellU p-wellF p)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-
        (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p)+
        beta p*CurieWeiss.phaseResidual (beta p) (s p)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-(3/40:ℝ)*L p+
        (27/200:ℝ)*p.delta*L p+(3/8:ℝ)*p.delta^4|≤
          C*(p.delta^2*L p+p.delta^5+1/(p.N:ℝ)+Real.exp (-c*K p))) ∧
    ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
      (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
      (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
      (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
      (W X R I : ∀ n : ℕ,Ω n → ContinuousPath),
      (∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n)) →
      (∀ n : ℕ,IsStoppedSourceSolution (p n)
        (nearestSourceInitial (p n) (i n))
        (μ n) (F n) (W n) (X n) (R n) (I n)) →
      Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n => K (p n)) atTop atTop →
      let ratio : ℕ → ℝ := fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n));
      (Tendsto (fun n => (1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ)) →
        Tendsto (fun n => Real.log (ratio n)/L (p n)) atTop (𝓝 (3/40:ℝ)) ∧
        (Tendsto (fun n => L (p n)) atTop (𝓝 (0:ℝ)) →
          Tendsto (fun n => (ratio n-1)/L (p n)) atTop (𝓝 (3/40:ℝ)))) ∧
      (Tendsto (fun n => K (p n)*L (p n)) atTop atTop →
        Tendsto (fun n => (1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ))) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hUniform,hScalar,hSeq⟩ :=
    CurieWeiss.Hybrid.Deterministic.uniform_green_comparison_and_small_signal
  refine ⟨C,c,K0,hC,hc,hK0,?_,?_⟩
  · intro Ω inst μ instProb F W p i X R I hW hSol hLarge
    rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
      (generic_stopped_source_actual_first_hit_MFPT μ F W hW p i X R I hSol).2.2.2]
    exact hUniform p i hLarge
  · intro p i Ω inst μ instProb F W X R I hW hSol hδ hK
    dsimp only
    have he (n : ℕ) : (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n)) = GJ (p n) (i n)/GD (p n) (i n) := by
      rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
        (generic_stopped_source_actual_first_hit_MFPT (μ n) (F n) (W n) (hW n)
          (p n) (i n) (X n) (R n) (I n) (hSol n)).2.2.2]
    simpa only [he] using hSeq p i hδ hK

end
end
end CurieWeiss.Stochastic.ActualMFPT
