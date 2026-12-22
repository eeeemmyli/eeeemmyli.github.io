module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeGoodClockMeasurable
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeGoodClockAe

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem sampleLaw_map (p : Parameters) (start : State p) :
    (sampleLaw p start).map (Subtype.val : Sample p → RawSample p) = drivingLaw p start := by
  change ((drivingLaw p start).comap (Subtype.val : Sample p → RawSample p)).map Subtype.val = _
  have he := (MeasurableEmbedding.subtype_coe (goodClock_measurable p)).map_comap (drivingLaw p start)
  change (sampleLaw p start).map (Subtype.val : Sample p → RawSample p) = _ at he
  apply he.trans
  apply Measure.restrict_eq_self_of_ae_mem
  simpa [Subtype.range_coe] using goodClock_ae p start

end
end
end CurieWeiss.Stochastic.CTMC
