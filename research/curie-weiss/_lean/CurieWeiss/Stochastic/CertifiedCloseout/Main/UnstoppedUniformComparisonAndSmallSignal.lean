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
public theorem unstopped_uniform_comparison_and_small_signal :
    ∃ C c K0 : ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsUnstoppedSourceSolution p (nearestSourceInitial p i) μ F W X R I →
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
      (∀ n : ℕ,IsUnstoppedSourceSolution (p n)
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
  simpa only [nearestSourceInitial] using
    CurieWeiss.Stochastic.ReflectedDiffusionResearch.actual_global_uniform_comparison_and_small_signal

end
end
end CurieWeiss.Stochastic.ActualMFPT
