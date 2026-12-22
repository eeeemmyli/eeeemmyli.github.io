module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedWeight
import all CurieWeiss.Stochastic.CTMC.Support.NumericWeights

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

def embeddedPMF (p : Parameters) (i : State p) : PMF (State p) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (embeddedWeight p i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => embeddedWeight_nonneg p i j),
      embeddedWeight_sum, ENNReal.ofReal_one])

end
end
end CurieWeiss.Stochastic.CTMC
