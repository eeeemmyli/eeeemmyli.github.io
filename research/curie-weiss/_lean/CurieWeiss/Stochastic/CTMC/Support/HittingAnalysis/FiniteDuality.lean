module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.FiniteHittingLaw

/-!
Private finite pairing identities for the forward/backward probability bridge.
The generic recurrence premise below is an algebraic input; application to the
actual skeleton must supply it from the proved endpoint law, not assume it.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem finite_pairing_step {I : Type*} [Fintype I]
    (a q : I → ℝ≥0∞) (P : I → I → ℝ≥0∞) :
    (∑ j : I, (∑ i : I, a i * P i j) * q j) =
      ∑ i : I, a i * (∑ j : I, P i j * q j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private def backwardFinite {I : Type*} [Fintype I]
    (P : I → I → ℝ≥0∞) (terminal : I → ℝ≥0∞) : ℕ → I → ℝ≥0∞ :=
  Nat.rec terminal (fun _ rec i => ∑ j : I, P i j * rec j)

private theorem finite_forward_backward_pairing {I : Type*} [Fintype I]
    (P : I → I → ℝ≥0∞) (terminal : I → ℝ≥0∞)
    (a : ℕ → I → ℝ≥0∞)
    (ha : ∀ n j, a (n+1) j = ∑ i : I, a n i * P i j) :
    ∀ n m : ℕ,
      (∑ i : I, a n i * backwardFinite P terminal m i) =
        ∑ i : I, a 0 i * backwardFinite P terminal (n+m) i := by
  intro n
  induction n with
  | zero => intro m; simp only [Nat.zero_add]
  | succ n ih =>
      intro m
      calc
        _ = ∑ j : I, (∑ i : I, a n i * P i j) * backwardFinite P terminal m j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [ha n j]
        _ = ∑ i : I, a n i * (∑ j : I, P i j * backwardFinite P terminal m j) :=
          finite_pairing_step _ _ _
        _ = ∑ i : I, a n i * backwardFinite P terminal (m+1) i := rfl
        _ = ∑ i : I, a 0 i * backwardFinite P terminal (n+(m+1)) i := ih (m+1)
        _ = _ := by rw [Nat.succ_add, Nat.add_succ]

private def killedWeight (p : Parameters) (i j : State p) : ℝ≥0∞ :=
  if i = targetState p ∨ j = targetState p then 0 else
    ENNReal.ofReal (embeddedWeight p i j)

private def aliveMass (p : Parameters) (start : State p) (n : ℕ) (j : State p) : ℝ≥0∞ :=
  skeletonLaw p start {y |
    Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = j}

private theorem aliveMass_target (p : Parameters) (start : State p) (n : ℕ) :
    aliveMass p start n (targetState p) = 0 := by
  unfold aliveMass
  have he : {y : ℕ → State p |
      Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = targetState p} = ∅ := by
    ext y
    constructor
    · intro h
      exact False.elim (((avoidingPrefix_iff p n y).mp h.1 n le_rfl) h.2)
    · exact False.elim
  rw [he, measure_empty]

private theorem aliveMass_killed_recurrence (p : Parameters) (start : State p) (n : ℕ)
    (j : State p) :
    aliveMass p start (n+1) j =
      ∑ i : State p, aliveMass p start n i * killedWeight p i j := by
  classical
  change skeletonLaw p start {y |
    Preorder.frestrictLe (n+1) y ∈ avoidingPrefix p (n+1) ∧ y (n+1) = j} = _
  rw [skeleton_avoiding_endpoint_recurrence]
  change (if j = targetState p then 0 else
    ∑ i : State p, aliveMass p start n i * ENNReal.ofReal (embeddedWeight p i j)) = _
  by_cases hj : j = targetState p
  · simp [hj, killedWeight]
  · rw [if_neg hj]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hit : i = targetState p
    · subst i
      rw [aliveMass_target]
      simp
    · simp only [killedWeight, hit, hj, false_or, if_false]

private theorem avoidingPrefix_zero_iff (p : Parameters) (y : ℕ → State p) :
    Preorder.frestrictLe 0 y ∈ avoidingPrefix p 0 ↔ y 0 ≠ targetState p := by
  rw [avoidingPrefix_iff]
  constructor
  · exact fun h => h 0 le_rfl
  · intro h k hk
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [he] using h

private theorem aliveMass_initial (p : Parameters) (start j : State p) :
    aliveMass p start 0 j =
      if j = start then (if start = targetState p then 0 else 1) else 0 := by
  classical
  let A : Set (State p) := {i | i ≠ targetState p ∧ i = j}
  have he : {y : ℕ → State p |
      Preorder.frestrictLe 0 y ∈ avoidingPrefix p 0 ∧ y 0 = j} =
      (fun y : ℕ → State p => y 0) ⁻¹' A := by
    ext y
    exact and_congr_left (fun _ => avoidingPrefix_zero_iff p y)
  unfold aliveMass
  rw [he, ← Measure.map_apply (measurable_pi_apply 0) (A.to_countable.measurableSet),
    skeleton_initial]
  by_cases hs : start = targetState p <;> by_cases hj : j = start <;>
    simp [Measure.dirac_apply, A, hs, hj, eq_comm]

private theorem killed_backward_target_zero (p : Parameters) (n : ℕ) :
    backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1)
      n (targetState p) = 0 := by
  cases n <;> simp [backwardFinite, killedWeight]

private theorem actual_survival_backward_recursion (p : Parameters) (start : State p)
    (n : ℕ) :
    skeletonLaw p start {y | Preorder.frestrictLe n y ∈ avoidingPrefix p n} =
      backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) n start := by
  classical
  calc
    _ = ∑ i : State p, aliveMass p start n i := by
      exact finite_event_partition (skeletonLaw p start) _ (fun y => y n) (measurable_pi_apply n)
    _ = ∑ i : State p, aliveMass p start n i *
        backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) 0 i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hit : i = targetState p
      · subst i
        simp [aliveMass_target, backwardFinite]
      · simp [backwardFinite, hit]
    _ = ∑ i : State p, aliveMass p start 0 i *
        backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) (n+0) i :=
      finite_forward_backward_pairing (killedWeight p) _ (aliveMass p start)
        (aliveMass_killed_recurrence p start) n 0
    _ = _ := by
      simp_rw [aliveMass_initial]
      by_cases hs : start = targetState p
      · simp [hs, killed_backward_target_zero]
      · simp [hs]

end
end CurieWeiss.Stochastic.CTMC
