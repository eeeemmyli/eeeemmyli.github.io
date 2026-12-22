module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.ExitRate
public import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedWeight

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

private theorem exitRate_pos_le (p : Parameters) (i : State p) :
    0 < exitRate p i ∧ exitRate p i ≤ (p.N : ℝ) := by
  have hi : i.val ≤ p.N := by omega
  have hu := StochasticResearch.upward_rate_bounds p.N i.val (beta p) hi
  have hd := StochasticResearch.downward_rate_bounds p.N i.val (beta p)
  constructor
  · unfold exitRate
    by_cases hlt : i.val < p.N
    · exact add_pos_of_pos_of_nonneg (upwardRate_pos p.N i.val (beta p) hlt) hd.1
    · have hk : 0 < i.val := by have := p.N_pos; omega
      exact add_pos_of_nonneg_of_pos hu.1 (downwardRate_pos p.N i.val (beta p) hk)
  · unfold exitRate
    linarith [hu.2, hd.2]

private theorem embeddedWeight_nonneg (p : Parameters) (i j : State p) :
    0 ≤ embeddedWeight p i j := by
  have hi : i.val ≤ p.N := by omega
  have hu := StochasticResearch.upward_rate_bounds p.N i.val (beta p) hi
  have hd := StochasticResearch.downward_rate_bounds p.N i.val (beta p)
  have he := (exitRate_pos_le p i).1.le
  unfold embeddedWeight
  apply add_nonneg
  · split_ifs
    · exact div_nonneg hu.1 he
    · exact le_rfl
  · split_ifs
    · exact div_nonneg hd.1 he
    · exact le_rfl

private theorem upward_row_sum (p : Parameters) (i : State p) :
    (∑ j : State p,
      if j.val = i.val + 1 then upwardRate p.N i.val (beta p) / exitRate p i else 0) =
      upwardRate p.N i.val (beta p) / exitRate p i := by
  classical
  by_cases hlt : i.val < p.N
  · let u : State p := ⟨i.val + 1, by omega⟩
    calc
      _ = (if u.val = i.val + 1 then
          upwardRate p.N i.val (beta p) / exitRate p i else 0) := by
        apply Finset.sum_eq_single u
        · intro j hj hju
          have hn : j.val ≠ i.val + 1 := by
            intro he
            apply hju
            apply Fin.ext
            exact he
          simp only [hn, if_false]
        · simp
      _ = _ := by simp [u]
  · have hi : i.val = p.N := by have := i.isLt; omega
    simp [hi, upwardRate_at_N]

private theorem downward_row_sum (p : Parameters) (i : State p) :
    (∑ j : State p,
      if i.val = j.val + 1 then downwardRate p.N i.val (beta p) / exitRate p i else 0) =
      downwardRate p.N i.val (beta p) / exitRate p i := by
  classical
  by_cases hpos : 0 < i.val
  · let d : State p := ⟨i.val - 1, by have := i.isLt; omega⟩
    calc
      _ = (if i.val = d.val + 1 then
          downwardRate p.N i.val (beta p) / exitRate p i else 0) := by
        apply Finset.sum_eq_single d
        · intro j hj hjd
          have hn : i.val ≠ j.val + 1 := by
            intro he
            apply hjd
            apply Fin.ext
            change j.val = i.val - 1
            omega
          simp only [hn, if_false]
        · simp
      _ = _ := by
        have h : i.val = d.val + 1 := by
          dsimp [d]
          omega
        exact if_pos h
  · have hi : i.val = 0 := by omega
    simp [hi, downwardRate_zero]

private theorem embeddedWeight_sum (p : Parameters) (i : State p) :
    (∑ j : State p, embeddedWeight p i j) = 1 := by
  classical
  simp_rw [embeddedWeight]
  rw [Finset.sum_add_distrib, upward_row_sum, downward_row_sum, ← add_div]
  change exitRate p i / exitRate p i = 1
  exact div_self (exitRate_pos_le p i).1.ne'

end
end
end CurieWeiss.Stochastic.CTMC
