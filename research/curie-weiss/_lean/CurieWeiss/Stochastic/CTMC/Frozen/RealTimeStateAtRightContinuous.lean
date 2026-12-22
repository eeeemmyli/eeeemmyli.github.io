module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAt
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem stateAt_rightContinuous (p : Parameters) (ω : Sample p) (t : ℝ≥0) :
    ContinuousWithinAt (stateAt p ω) (Ici t) t := by
  let n := clockIndex p ω t
  have hi := (clockIndex_characterization p ω t n).mp rfl
  let u : ℝ≥0 := ⟨clockSum p ω.val (n + 1), le_trans t.property hi.2.le⟩
  have htu : t < u := hi.2
  have he : ∀ᶠ v in 𝓝[Ici t] t, stateAt p ω v = stateAt p ω t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds htu).filter_mono nhdsWithin_le_nhds] with v hv huv
    have hvindex : clockIndex p ω v = n := by
      apply (clockIndex_characterization p ω v n).mpr
      exact ⟨le_trans hi.1 (show (t : ℝ) ≤ (v : ℝ) from hv), huv⟩
    simp [stateAt, hvindex, n]
  exact (continuousWithinAt_const : ContinuousWithinAt
    (fun _ : ℝ≥0 => stateAt p ω t) (Ici t) t).congr_of_eventuallyEq he rfl

end
end
end CurieWeiss.Stochastic.CTMC
