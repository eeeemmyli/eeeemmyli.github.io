module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.MarkLawProbability

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

instance drivingLaw_probability (p : Parameters) (start : State p) :
    IsProbabilityMeasure (drivingLaw p start) := by unfold drivingLaw; infer_instance

end
end
end CurieWeiss.Stochastic.CTMC
