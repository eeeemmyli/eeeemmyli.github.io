module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.MeanResolvent
import all CurieWeiss.StochasticResearch.InitialBoundary
import CurieWeiss.Comparison.Frozen.NormalizedGJRescaling

/-!
Private actual hitting-mean identification by the existing exact backward
uniqueness theorem. No physical-time Markov or generator assertion is made.
The auxiliary Nat function is a proof-only extension: every index consumed
by backward uniqueness is proved physical (at most N). Its outside value
is never used to define a model, a rate, or a hitting time.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem sum_up_payoff (p : Parameters) (i : State p) (f : State p → ℝ)
    (hi : i.val < p.N) :
    (∑ j : State p,
      (if j.val = i.val+1 then upwardRate p.N i.val (beta p) / exitRate p i else 0) * f j) =
      upwardRate p.N i.val (beta p) / exitRate p i * f ⟨i.val+1, by omega⟩ := by
  classical
  let u : State p := ⟨i.val+1, by omega⟩
  calc
    _ = (if u.val = i.val+1 then upwardRate p.N i.val (beta p) / exitRate p i else 0) * f u := by
      apply Finset.sum_eq_single u
      · intro j hj hju
        have hn : j.val ≠ i.val+1 := by
          intro he
          apply hju
          exact Fin.ext he
        simp only [if_neg hn, zero_mul]
      · simp
    _ = _ := by simp [u]

private theorem sum_down_payoff (p : Parameters) (i : State p) (f : State p → ℝ) :
    (∑ j : State p,
      (if i.val = j.val+1 then downwardRate p.N i.val (beta p) / exitRate p i else 0) * f j) =
      downwardRate p.N i.val (beta p) / exitRate p i * f ⟨i.val-1, by have := i.isLt; omega⟩ := by
  classical
  by_cases hpos : 0 < i.val
  · let d : State p := ⟨i.val-1, by have := i.isLt; omega⟩
    calc
      _ = (if i.val = d.val+1 then downwardRate p.N i.val (beta p) / exitRate p i else 0) * f d := by
        apply Finset.sum_eq_single d
        · intro j hj hjd
          have hn : ¬ i.val = j.val+1 := by
            intro he
            apply hjd
            apply Fin.ext
            change j.val = i.val-1
            omega
          simp only [if_neg hn, zero_mul]
        · simp
      _ = _ := by
        have h : i.val = d.val+1 := by dsimp [d]; omega
        rw [if_pos h]
  · have hi : i.val = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hi, downwardRate_zero]

private theorem embedded_row_payoff (p : Parameters) (i : State p) (f : State p → ℝ)
    (hi : i.val < p.N) :
    (∑ j : State p, embeddedWeight p i j * f j) =
      upwardRate p.N i.val (beta p) / exitRate p i * f ⟨i.val+1, by omega⟩ +
      downwardRate p.N i.val (beta p) / exitRate p i * f ⟨i.val-1, by have := i.isLt; omega⟩ := by
  simp_rw [embeddedWeight, add_mul]
  rw [Finset.sum_add_distrib, sum_up_payoff p i f hi, sum_down_payoff p i f]

private def meanAtIndex (p : Parameters) (k : ℕ) : ℝ :=
  if hk : k ≤ p.N then actualMeanReal p ⟨k, Nat.lt_succ_of_le hk⟩ else 0

private theorem meanAtIndex_eq (p : Parameters) (k : ℕ) (hk : k ≤ p.N) :
    meanAtIndex p k = actualMeanReal p ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [meanAtIndex, dif_pos hk]

private theorem actual_mean_index_rate (p : Parameters) (k : ℕ) (hk : k < b p) :
    upwardRate p.N k (beta p) * (meanAtIndex p (k+1) - meanAtIndex p k) +
      downwardRate p.N k (beta p) * (meanAtIndex p (k-1) - meanAtIndex p k) = -1 := by
  have hbN : b p ≤ p.N := Nat.div_le_self p.N 2
  have hkN : k < p.N := hk.trans_le hbN
  let i : State p := ⟨k, by omega⟩
  have hi : i ≠ targetState p := by
    intro he
    have hv := congrArg Fin.val he
    change k = b p at hv
    omega
  have he := actualMeanReal_first_step p i hi
  rw [embedded_row_payoff p i (actualMeanReal p) hkN] at he
  have hExit : exitRate p i ≠ 0 := (exitRate_pos_le p i).1.ne'
  have h0 := meanAtIndex_eq p k hkN.le
  have hu := meanAtIndex_eq p (k+1) (by omega)
  have hd := meanAtIndex_eq p (k-1) (by omega)
  rw [h0, hu, hd]
  field_simp [hExit] at he
  simp only [exitRate] at he
  dsimp only [i] at he
  nlinarith only [he]

private theorem actual_mean_index_boundary (p : Parameters) : meanAtIndex p (b p) = 0 := by
  rw [meanAtIndex_eq p (b p) (Nat.div_le_self p.N 2)]
  exact actualMeanReal_target_zero p

private theorem actual_mean_index_eq_jumpGreen (p : Parameters) (k : ℕ) (hk : k ≤ b p) :
    meanAtIndex p k = CurieWeiss.jumpGreen p.N (b p) k (beta p) := by
  apply CurieWeiss.jumpGreen_unique_backward p.N (b p) (beta p) (meanAtIndex p)
    (b_pos p) (Nat.div_le_self p.N 2) (actual_mean_index_boundary p) ?_ ?_ k hk
  · have h := actual_mean_index_rate p 0 (b_pos p)
    simpa only [downwardRate_zero, zero_mul, add_zero] using h
  · intro j hj
    have h := actual_mean_index_rate p (j+1) hj
    simpa only [show j+1+1 = j+2 by omega, Nat.add_sub_cancel] using h

private theorem actual_jump_mean_eq_GJ (p : Parameters) (i : Initial p) :
    (∫ ω : Sample p, (firstHittingTime p ω).toReal ∂sampleLaw p i.val) = GJ p i := by
  change actualMeanReal p i.val = GJ p i
  rw [normalized_GJ_rescaling]
  have hi := CurieWeiss.StochasticResearch.initial_le_target p i
  have hkN : i.val.val ≤ p.N := Nat.le_of_lt_succ i.val.isLt
  have hphysical := meanAtIndex_eq p i.val.val hkN
  have hgreen := actual_mean_index_eq_jumpGreen p i.val.val hi
  exact hphysical.symm.trans hgreen

end
end CurieWeiss.Stochastic.CTMC
