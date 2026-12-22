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
public theorem stopped_q24 :
    ∃ C K0 : ℝ,0<C ∧ 1≤K0 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsStoppedSourceSolution p (nearestSourceInitial p i) μ F W X R I →
      K0≤K p →
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-(3/40:ℝ)*L p|≤
        C*(p.delta*L p+p.delta^4+1/K p) ∧
      p.delta^4/L p=1/((p.N:ℝ)*p.delta) ∧
      1/((p.N:ℝ)*p.delta)=p.delta/K p := by
  obtain ⟨C,K0,hC,hK,hDet⟩ := CurieWeiss.Hybrid.Deterministic.green_q24
  refine ⟨C,K0,hC,hK,?_⟩
  intro Ω inst μ instProb F W p i X R I hW hSol hLarge
  rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
    (generic_stopped_source_actual_first_hit_MFPT μ F W hW p i X R I hSol).2.2.2]
  exact hDet p i hLarge

end
end
end CurieWeiss.Stochastic.ActualMFPT
