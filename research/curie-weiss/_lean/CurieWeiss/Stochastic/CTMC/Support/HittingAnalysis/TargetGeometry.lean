module

import all CurieWeiss.Stochastic.CTMC.Support.NumericWeights
import all CurieWeiss.Stochastic.CTMC.Frozen.RealTimeTargetState
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Iterate

/-!
Private finite-state geometry and positive target-directed transition bounds.
No assertion about a path law or a hitting probability is made in this module.
-/
set_option autoImplicit false
open scoped BigOperators

namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem embeddedWeight_up_pos (p : Parameters) (i j : State p)
    (h : j.val = i.val + 1) : 0 < embeddedWeight p i j := by
  have hi : i.val < p.N := by have := j.isLt; omega
  have hn : ¬ i.val = j.val + 1 := by omega
  unfold embeddedWeight
  rw [if_pos h, if_neg hn, add_zero]
  exact div_pos (upwardRate_pos p.N i.val (beta p) hi) (exitRate_pos_le p i).1

private theorem embeddedWeight_down_pos (p : Parameters) (i j : State p)
    (h : i.val = j.val + 1) : 0 < embeddedWeight p i j := by
  have hi : 0 < i.val := by omega
  have hn : ¬ j.val = i.val + 1 := by omega
  unfold embeddedWeight
  rw [if_neg hn, if_pos h, zero_add]
  exact div_pos (downwardRate_pos p.N i.val (beta p) hi) (exitRate_pos_le p i).1

private def targetMove (p : Parameters) (i : State p) : State p :=
  if hlt : i.val < b p then
    ⟨i.val + 1, by have hb := Nat.div_le_self p.N 2; dsimp [b] at hlt; omega⟩
  else if hgt : b p < i.val then
    ⟨i.val - 1, by have := i.isLt; omega⟩
  else i

private def targetDistance (p : Parameters) (i : State p) : ℕ :=
  (i.val - b p) + (b p - i.val)

private theorem targetMove_positive (p : Parameters) (i : State p)
    (hne : i ≠ targetState p) : 0 < embeddedWeight p i (targetMove p i) := by
  by_cases hlt : i.val < b p
  · apply embeddedWeight_up_pos
    simp only [targetMove, dif_pos hlt]
  · by_cases hgt : b p < i.val
    · apply embeddedWeight_down_pos
      simp only [targetMove, dif_neg hlt, dif_pos hgt]
      omega
    · exfalso
      apply hne
      apply Fin.ext
      change i.val = b p
      omega

private theorem targetMove_progress (p : Parameters) (i : State p)
    (hne : i ≠ targetState p) :
    targetDistance p (targetMove p i) + 1 = targetDistance p i := by
  by_cases hlt : i.val < b p
  · simp only [targetMove, dif_pos hlt, targetDistance]
    omega
  · by_cases hgt : b p < i.val
    · simp only [targetMove, dif_neg hlt, dif_pos hgt, targetDistance]
      omega
    · exfalso
      apply hne
      apply Fin.ext
      change i.val = b p
      omega

private theorem targetDistance_le_N (p : Parameters) (i : State p) :
    targetDistance p i ≤ p.N := by
  have hi := i.isLt
  have hb : b p ≤ p.N := Nat.div_le_self p.N 2
  unfold targetDistance
  omega

private theorem target_transition_floor (p : Parameters) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ i : State p, i ≠ targetState p → ε ≤ embeddedWeight p i (targetMove p i) := by
  classical
  let f : State p → ℝ := fun i =>
    if i = targetState p then 1 else embeddedWeight p i (targetMove p i)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  have hf : ∀ i : State p, 0 < f i := by
    intro i
    dsimp [f]
    split_ifs with he
    · norm_num
    · exact targetMove_positive p i he
  have hm : 0 < m := by
    exact (Finset.lt_inf'_iff (f := f) Finset.univ_nonempty).mpr (fun i hi => hf i)
  refine ⟨min 1 m, lt_min (by norm_num) hm, min_le_left _ _, ?_⟩
  intro i hi
  have hmi : m ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
  have hfval : f i = embeddedWeight p i (targetMove p i) := if_neg hi
  exact (min_le_right 1 m).trans (hfval ▸ hmi)

private theorem targetDistance_zero_iff (p : Parameters) (i : State p) :
    targetDistance p i = 0 ↔ i = targetState p := by
  constructor
  · intro hd
    apply Fin.ext
    change i.val = b p
    unfold targetDistance at hd
    omega
  · intro hi
    subst i
    simp [targetDistance, targetState]

private theorem targetMove_iterate_hit (p : Parameters) (i : State p) :
    (targetMove p)^[targetDistance p i] i = targetState p := by
  generalize hd : targetDistance p i = d
  induction d using Nat.strong_induction_on generalizing i with
  | ind d ih =>
      by_cases hi : i = targetState p
      · subst i
        have hz : d = 0 := by
          have hzero := (targetDistance_zero_iff p (targetState p)).mpr rfl
          omega
        subst d
        rw [hz]
        rfl
      · have hp := targetMove_progress p i hi
        have hlt : targetDistance p (targetMove p i) < d := by omega
        have hs : d = targetDistance p (targetMove p i) + 1 := by omega
        rw [hs, Function.iterate_succ_apply]
        exact ih (targetDistance p (targetMove p i)) hlt (targetMove p i) rfl

private theorem targetMove_reaches_within_N (p : Parameters) (i : State p) :
    ∃ n : ℕ, n ≤ p.N ∧ (targetMove p)^[n] i = targetState p :=
  ⟨targetDistance p i, targetDistance_le_N p i, targetMove_iterate_hit p i⟩

end
end CurieWeiss.Stochastic.CTMC
