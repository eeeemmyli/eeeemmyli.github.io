module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.HistoryKernel
public import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernelIsMarkov

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

instance historyKernel_isMarkov (p : Parameters) (n : ℕ) :
    IsMarkovKernel (historyKernel p n) := by unfold historyKernel; infer_instance

end
end
end CurieWeiss.Stochastic.CTMC
