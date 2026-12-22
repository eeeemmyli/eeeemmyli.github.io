module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem clockIndex_measurable (p : Parameters) (t : ℝ≥0) :
    Measurable (fun ω : Sample p => clockIndex p ω t) := by
  apply measurable_to_nat
  intro x
  change MeasurableSet {ω : Sample p | clockIndex p ω t = clockIndex p x t}
  have he : {ω : Sample p | clockIndex p ω t = clockIndex p x t} =
      {ω : Sample p | clockSum p ω.val (clockIndex p x t) ≤ (t : ℝ) ∧
        (t : ℝ) < clockSum p ω.val (clockIndex p x t + 1)} := by
    ext ω
    exact clockIndex_characterization p ω t (clockIndex p x t)
  rw [he]
  exact (measurableSet_le ((renewal_measurable p _).comp measurable_subtype_coe) measurable_const).inter
    (measurableSet_lt measurable_const ((renewal_measurable p _).comp measurable_subtype_coe))

end
end
end CurieWeiss.Stochastic.CTMC
