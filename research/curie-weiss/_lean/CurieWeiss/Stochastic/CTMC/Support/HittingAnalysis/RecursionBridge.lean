module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.FiniteDuality
import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.FiniteRecursion

/-!
Private bridge to actual finite-horizon skeleton hitting probabilities.
All law identities are derived from the genuine forward endpoint recurrence;
no restart, hitting-probability or normalization identity is a hypothesis.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem backwardFinite_zero_eq {I : Type*} [Fintype I]
    (P : I → I → ℝ≥0∞) (terminal : I → ℝ≥0∞) (i : I) :
    backwardFinite P terminal 0 i = terminal i := by
  rfl

private theorem backwardFinite_succ_eq {I : Type*} [Fintype I]
    (P : I → I → ℝ≥0∞) (terminal : I → ℝ≥0∞) (n : ℕ) (i : I) :
    backwardFinite P terminal (n+1) i =
      ∑ j : I, P i j * backwardFinite P terminal n j := by
  rfl

private theorem finiteHitRecursion_target (p : Parameters) (n : ℕ) :
    finiteHitRecursion p n (targetState p) = 1 := by
  cases n <;> simp [finiteHitRecursion_zero, finiteHitRecursion_succ]

private theorem backward_survival_complement (p : Parameters) :
    ∀ n : ℕ, ∀ i : State p,
      backwardFinite (killedWeight p) (fun j => if j = targetState p then 0 else 1) n i =
        ENNReal.ofReal (1 - finiteHitRecursion p n i) := by
  intro n
  induction n with
  | zero =>
      intro i
      by_cases hi : i = targetState p <;> simp [backwardFinite_zero_eq, finiteHitRecursion_zero, hi]
  | succ n ih =>
      intro i
      by_cases hi : i = targetState p
      · subst i
        simp [killed_backward_target_zero, finiteHitRecursion_target]
      · have hid : 1 - (∑ j : State p, embeddedWeight p i j * finiteHitRecursion p n j) =
            ∑ j : State p, embeddedWeight p i j * (1 - finiteHitRecursion p n j) := by
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib, embeddedWeight_sum]
        rw [backwardFinite_succ_eq, finiteHitRecursion_succ, if_neg hi, hid]
        rw [ENNReal.ofReal_sum_of_nonneg (fun j hj =>
          mul_nonneg (embeddedWeight_nonneg p i j)
            (sub_nonneg.mpr (finiteHitRecursion_bounds p n j).2))]
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih j]
        by_cases htarget : j = targetState p
        · subst j
          simp [killedWeight, finiteHitRecursion_target]
        · simp only [killedWeight, hi, htarget, false_or, if_false]
          exact (ENNReal.ofReal_mul (embeddedWeight_nonneg p i j)).symm

private theorem actual_finite_hitting_probability (p : Parameters) (start : State p) (n : ℕ) :
    skeletonLaw p start {y | ∃ j : ℕ, j ≤ n ∧ y j = targetState p} =
      ENNReal.ofReal (finiteHitRecursion p n start) := by
  classical
  have hs : MeasurableSet {y : ℕ → State p |
      Preorder.frestrictLe n y ∈ avoidingPrefix p n} :=
    (avoidingPrefix_measurable p n).preimage (by fun_prop)
  have he : {y : ℕ → State p | ∃ j : ℕ, j ≤ n ∧ y j = targetState p} =
      {y : ℕ → State p | Preorder.frestrictLe n y ∈ avoidingPrefix p n}ᶜ := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, avoidingPrefix_iff,
      not_forall, not_not, exists_prop]
  rw [he, prob_compl_eq_one_sub hs, actual_survival_backward_recursion,
    backward_survival_complement, ENNReal.ofReal_sub 1 (finiteHitRecursion_bounds p n start).1,
    ENNReal.ofReal_one]
  apply ENNReal.sub_sub_cancel (by simp)
  exact (ENNReal.ofReal_le_ofReal (finiteHitRecursion_bounds p n start).2).trans_eq
    ENNReal.ofReal_one

private theorem actual_uniform_finite_block_hitting (p : Parameters) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ start : State p,
      ENNReal.ofReal α ≤
        skeletonLaw p start {y | ∃ j : ℕ, j ≤ p.N ∧ y j = targetState p} := by
  obtain ⟨α, hα, hα1, hαhit⟩ := finiteHitRecursion_uniform_block p
  refine ⟨α, hα, hα1, ?_⟩
  intro start
  rw [actual_finite_hitting_probability]
  exact ENNReal.ofReal_le_ofReal (hαhit start)

end
end CurieWeiss.Stochastic.CTMC
