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
public theorem unstopped_quartic_path_example :
  (∃ p : ℕ → Parameters,
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop ∧
    ∀ n : ℕ,(p n).delta=Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) ∧
  ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
    (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
    (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (W X R I : ∀ n : ℕ,Ω n → ContinuousPath),
    (∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n)) →
    (∀ n : ℕ,IsUnstoppedSourceSolution (p n) (nearestSourceInitial (p n) (i n))
      (μ n) (F n) (W n) (X n) (R n) (I n)) →
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop →
    (∀ n : ℕ,(p n).delta=Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) →
    (∀ᶠ n in atTop,∃ r : ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh (p n).N (beta (p n)) r=r) ∧
    ∀ r : ℕ → ℝ,
      (∀ᶠ n in atTop,0<r n ∧ r n<1 ∧ CurieWeiss.effectiveTanh (p n).N (beta (p n)) (r n)=r n) →
      Tendsto (fun n => (CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/(p n).delta^5)
        atTop (𝓝 (63/40:ℝ)) ∧
      Tendsto (fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n), (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n))) atTop (𝓝 (1:ℝ)) := by
  simpa only [nearestSourceInitial] using
    CurieWeiss.Stochastic.ReflectedDiffusionResearch.actual_global_quartic_path_example

end
end
end CurieWeiss.Stochastic.ActualMFPT
