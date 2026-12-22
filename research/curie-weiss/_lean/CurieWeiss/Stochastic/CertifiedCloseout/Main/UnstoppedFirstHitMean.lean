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
public theorem unstopped_first_hit_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p (nearestSourceInitial p i) μ F W X R I) :
    Measurable (fun ω : Ω => firstZeroHit (X ω)) ∧
    (∀ᵐ ω : Ω ∂μ,firstZeroHit (X ω)≠∞) ∧
    Integrable (fun ω : Ω => (firstZeroHit (X ω)).toReal) μ ∧
    (∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ)=GD p i := by
  exact CurieWeiss.Stochastic.ReflectedDiffusionResearch.actual_global_first_hit_mean μ F W hW p i X R I hSol

end
end
end CurieWeiss.Stochastic.ActualMFPT
