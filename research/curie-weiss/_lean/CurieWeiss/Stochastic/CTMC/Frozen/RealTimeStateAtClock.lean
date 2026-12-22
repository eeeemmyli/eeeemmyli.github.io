module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAt
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockNonneg
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem stateAt_clock (p : Parameters) (ω : Sample p) (n : ℕ) :
    stateAt p ω ⟨clockSum p ω.val n, sampleClock_nonneg p ω n⟩ = ω.val.1 n := by
  have hi : clockIndex p ω ⟨clockSum p ω.val n, sampleClock_nonneg p ω n⟩ = n :=
    (clockIndex_characterization p ω _ n).mpr
      ⟨le_rfl, sampleClock_strictMono p ω (Nat.lt_succ_self n)⟩
  simp [stateAt, hi]

end
end
end CurieWeiss.Stochastic.CTMC
