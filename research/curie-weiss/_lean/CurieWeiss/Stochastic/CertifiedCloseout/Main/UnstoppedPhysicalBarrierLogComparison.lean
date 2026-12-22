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
public theorem unstopped_physical_barrier_log_comparison :
  ∃ C c K0 : ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
  ∀ p : Parameters,K0≤K p →
    (∃! r : ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r=r) ∧
    ∀ r : ℝ,0<r → r<1 → CurieWeiss.effectiveTanh p.N (beta p) r=r →
    ∀ (i : Initial p) {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsUnstoppedSourceSolution p (nearestSourceInitial p i) μ F W X R I →
      0<(∫ ω : CurieWeiss.Stochastic.CTMC.Sample p, (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val) ∧ 0<(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p, (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-(p.N:ℝ)*
        (CurieWeiss.exactPotential p.N (beta p) r-wellF p)+
        Real.log (Real.cosh (beta p*s p))|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  simpa only [nearestSourceInitial] using
    CurieWeiss.Stochastic.ReflectedDiffusionResearch.actual_global_physical_barrier_log_comparison

end
end
end CurieWeiss.Stochastic.ActualMFPT
