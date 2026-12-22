module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.MarkLaw

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

theorem marks_independent :
    iIndepFun (fun n : ℕ => fun e : ℕ → ℝ => e n) markLaw :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)

end
end
end CurieWeiss.Stochastic.CTMC
