module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLawMap
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtZero

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem initial_marginal (p : Parameters) (start : State p) :
    (sampleLaw p start).map (fun ω => stateAt p ω 0) = Measure.dirac start := by
  have he : (fun ω : Sample p => stateAt p ω 0) = (fun ω => ω.val.1 0) :=
    funext (stateAt_zero p)
  rw [he]
  calc
    _ = ((sampleLaw p start).map (Subtype.val : Sample p → RawSample p)).map
        (fun q : RawSample p => q.1 0) := by
      symm
      exact Measure.map_map (μ := sampleLaw p start)
        ((measurable_pi_apply 0).comp measurable_fst) measurable_subtype_coe
    _ = (drivingLaw p start).map (fun q : RawSample p => q.1 0) := by rw [sampleLaw_map]
    _ = ((drivingLaw p start).map Prod.fst).map (fun y => y 0) := by
      symm
      exact Measure.map_map (μ := drivingLaw p start) (measurable_pi_apply 0) measurable_fst
    _ = Measure.dirac start := by
      simp [drivingLaw, skeleton_initial]

end
end
end CurieWeiss.Stochastic.CTMC
