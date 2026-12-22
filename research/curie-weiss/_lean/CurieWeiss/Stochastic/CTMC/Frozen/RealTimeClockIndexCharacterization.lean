module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndex

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem clockIndex_characterization (p : Parameters) (ω : Sample p) (t : ℝ≥0) (n : ℕ) :
    clockIndex p ω t = n ↔
      clockSum p ω.val n ≤ (t : ℝ) ∧ (t : ℝ) < clockSum p ω.val (n + 1) := by
  have hi : clockSum p ω.val (clockIndex p ω t) ≤ (t : ℝ) ∧
      (t : ℝ) < clockSum p ω.val (clockIndex p ω t + 1) :=
    Classical.choose_spec (clockInterval_existsUnique p ω t).exists
  constructor
  · intro h
    rw [← h]
    exact hi
  · intro hn
    exact (clockInterval_existsUnique p ω t).unique hi hn

end
end
end CurieWeiss.Stochastic.CTMC
