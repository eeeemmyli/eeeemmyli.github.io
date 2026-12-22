module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.TargetGeometry

/-!
Private actual-kernel finite recursion. Its inequalities are deterministic.
Identification with skeleton hitting-event probabilities is a separate obligation.
This candidate requires the predecessor TargetGeometry to pass its proof gate.
-/
set_option autoImplicit false
open scoped BigOperators

namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private def finiteHitRecursion (p : Parameters) : ℕ → State p → ℝ :=
  Nat.rec (fun i => if i = targetState p then 1 else 0)
    (fun _ rec i => if i = targetState p then 1 else
      ∑ j : State p, embeddedWeight p i j * rec j)

private theorem finiteHitRecursion_zero (p : Parameters) (i : State p) :
    finiteHitRecursion p 0 i = (if i = targetState p then 1 else 0) := by
  rfl

private theorem finiteHitRecursion_succ (p : Parameters) (n : ℕ) (i : State p) :
    finiteHitRecursion p (n+1) i = (if i = targetState p then 1 else
      ∑ j : State p, embeddedWeight p i j * finiteHitRecursion p n j) := by
  rfl

private theorem finiteHitRecursion_bounds (p : Parameters) :
    ∀ n : ℕ, ∀ i : State p,
      0 ≤ finiteHitRecursion p n i ∧ finiteHitRecursion p n i ≤ 1 := by
  intro n
  induction n with
  | zero =>
      intro i
      simp only [finiteHitRecursion_zero]
      split_ifs <;> norm_num
  | succ n ih =>
      intro i
      by_cases hi : i = targetState p
      · simp [finiteHitRecursion_zero, finiteHitRecursion_succ, hi]
      · rw [finiteHitRecursion_succ, if_neg hi]
        constructor
        · exact Finset.sum_nonneg fun j hj =>
            mul_nonneg (embeddedWeight_nonneg p i j) (ih j).1
        · calc
            _ ≤ ∑ j : State p, embeddedWeight p i j * 1 := by
              apply Finset.sum_le_sum
              intro j hj
              exact mul_le_mul_of_nonneg_left (ih j).2 (embeddedWeight_nonneg p i j)
            _ = 1 := by simp only [mul_one]; exact embeddedWeight_sum p i

private theorem finiteHitRecursion_directed_lower (p : Parameters)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfloor : ∀ i : State p, i ≠ targetState p →
      ε ≤ embeddedWeight p i (targetMove p i)) :
    ∀ n : ℕ, ∀ i : State p, targetDistance p i ≤ n →
      ε ^ n ≤ finiteHitRecursion p n i := by
  intro n
  induction n with
  | zero =>
      intro i hi
      have heq := (targetDistance_zero_iff p i).mp (Nat.eq_zero_of_le_zero hi)
      simp [finiteHitRecursion_zero, finiteHitRecursion_succ, heq]
  | succ n ih =>
      intro i hi
      by_cases heq : i = targetState p
      · simpa [finiteHitRecursion, heq] using (pow_le_one₀ hε.le hε1 : ε ^ (n + 1) ≤ 1)
      · have hprogress := targetMove_progress p i heq
        have hnext : targetDistance p (targetMove p i) ≤ n := by omega
        have hrec := ih (targetMove p i) hnext
        have hweight := hfloor i heq
        rw [finiteHitRecursion_succ, if_neg heq]
        calc
          ε ^ (n + 1) = ε ^ n * ε := pow_succ ε n
          _ ≤ finiteHitRecursion p n (targetMove p i) *
              embeddedWeight p i (targetMove p i) :=
            mul_le_mul hrec hweight hε.le (finiteHitRecursion_bounds p n (targetMove p i)).1
          _ = embeddedWeight p i (targetMove p i) *
              finiteHitRecursion p n (targetMove p i) := mul_comm _ _
          _ ≤ ∑ j : State p, embeddedWeight p i j * finiteHitRecursion p n j := by
            exact Finset.single_le_sum
              (fun j hj => mul_nonneg (embeddedWeight_nonneg p i j)
                (finiteHitRecursion_bounds p n j).1) (Finset.mem_univ _)

private theorem finiteHitRecursion_uniform_block (p : Parameters) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ i : State p, α ≤ finiteHitRecursion p p.N i := by
  obtain ⟨ε, hε, hε1, hfloor⟩ := target_transition_floor p
  refine ⟨ε ^ p.N, pow_pos hε p.N, pow_le_one₀ hε.le hε1, ?_⟩
  intro i
  exact finiteHitRecursion_directed_lower p ε hε hε1 hfloor p.N i
    (targetDistance_le_N p i)

end
end CurieWeiss.Stochastic.CTMC
