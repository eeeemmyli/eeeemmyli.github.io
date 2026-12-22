module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeMeasurable
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtMeasurable
public import Mathlib.Topology.Order.Cadlag

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.ActualInitialGenerator

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem initial_generator (p : Parameters) (i : State p) (f : State p → ℝ) :
    Tendsto (fun t : ℝ =>
      ((∫ ω : Sample p, f (stateAt p ω (Real.toNNReal t)) ∂sampleLaw p i)-f i)/t)
      (𝓝[>] (0:ℝ))
      (𝓝 ((if h : i.val < p.N then upwardRate p.N i.val (beta p) *
          (f ⟨i.val+1, by omega⟩-f i) else 0) +
        (if h : 0 < i.val then downwardRate p.N i.val (beta p) *
          (f ⟨i.val-1, by have := i.isLt; omega⟩-f i) else 0))) := by
  exact actual_initial_generator p i f

end
end
end CurieWeiss.Stochastic.CTMC
