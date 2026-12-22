module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockTendsto

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem clockInterval_existsUnique (p : Parameters) (ω : Sample p) (t : ℝ≥0) :
    ∃! n : ℕ, clockSum p ω.val n ≤ (t : ℝ) ∧ (t : ℝ) < clockSum p ω.val (n + 1) := by
  exact renewal_interval_existsUnique (clockSum p ω.val) (by simp [clockSum])
    (sampleClock_strictMono p ω) (sampleClock_tendsto p ω) t t.property

end
end
end CurieWeiss.Stochastic.CTMC
