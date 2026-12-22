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

theorem embedded_rates_recovered (p : Parameters) (i j : State p) :
    exitRate p i * embeddedWeight p i j =
      (if j.val = i.val + 1 then upwardRate p.N i.val (beta p) else 0) +
      (if i.val = j.val + 1 then downwardRate p.N i.val (beta p) else 0) := by
  have he := (exitRate_pos_le p i).1.ne'
  unfold embeddedWeight
  split_ifs <;> field_simp [he] <;> ring

end
end
end CurieWeiss.Stochastic.CTMC
