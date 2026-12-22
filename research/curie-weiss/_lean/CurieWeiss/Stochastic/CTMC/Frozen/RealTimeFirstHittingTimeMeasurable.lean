module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeClockInf

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem firstHittingTime_measurable (p : Parameters) :
    Measurable (firstHittingTime p) := by
  classical
  have he : firstHittingTime p = (fun ω : Sample p =>
      ⨅ n : ℕ, if ω.val.1 n = targetState p then ENNReal.ofReal (clockSum p ω.val n) else ∞) := by
    funext ω
    rw [firstHittingTime_clockInf]
    congr 1
    funext n
    by_cases hn : ω.val.1 n = targetState p <;> simp [hn]
  rw [he]
  apply Measurable.iInf
  intro n
  apply Measurable.ite
  · exact measurableSet_eq_fun
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_subtype_coe)) measurable_const
  · exact ((renewal_measurable p n).comp measurable_subtype_coe).ennreal_ofReal
  · exact measurable_const

end
end
end CurieWeiss.Stochastic.CTMC
