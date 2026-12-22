module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTime
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtClock

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem firstHittingTime_clockInf (p : Parameters) (ω : Sample p) :
    firstHittingTime p ω =
      ⨅ (n : ℕ) (_ : ω.val.1 n = targetState p), ENNReal.ofReal (clockSum p ω.val n) := by
  apply le_antisymm
  · apply le_iInf
    intro n
    apply le_iInf
    intro hn
    let t : ℝ≥0 := ⟨clockSum p ω.val n, sampleClock_nonneg p ω n⟩
    have hh : stateAt p ω t = targetState p := (stateAt_clock p ω n).trans hn
    have hle : firstHittingTime p ω ≤ (t : ℝ≥0∞) :=
      iInf_le_of_le t (iInf_le_of_le hh le_rfl)
    calc
      firstHittingTime p ω ≤ (t : ℝ≥0∞) := hle
      _ = ENNReal.ofReal (clockSum p ω.val n) := ENNReal.ofReal_coe_nnreal.symm
  · unfold firstHittingTime
    apply le_iInf
    intro t
    apply le_iInf
    intro ht
    have hi := (clockIndex_characterization p ω t (clockIndex p ω t)).mp rfl
    have hh : ω.val.1 (clockIndex p ω t) = targetState p := ht
    exact iInf_le_of_le (clockIndex p ω t)
      (iInf_le_of_le hh (ENNReal.ofReal_le_coe.mpr hi.1))

end
end
end CurieWeiss.Stochastic.CTMC
