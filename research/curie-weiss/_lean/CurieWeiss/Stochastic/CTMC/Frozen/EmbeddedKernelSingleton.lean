module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernel

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

theorem embeddedKernel_singleton (p : Parameters) (i j : State p) :
    embeddedKernel p i {j} = ENNReal.ofReal (embeddedWeight p i j) := by
  change (embeddedPMF p i).toMeasure {j} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  rfl

end
end
end CurieWeiss.Stochastic.CTMC
