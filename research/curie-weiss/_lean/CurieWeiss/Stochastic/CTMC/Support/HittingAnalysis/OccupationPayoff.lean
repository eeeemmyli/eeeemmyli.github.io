module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.OccupationMean
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
Private finite occupation-cost identity and actual forward/backward payoff
bridge. No restart identity is assumed. Extended mean equals the actual
killed-kernel occupation series, not a Green-defined expectation.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem occupation_cost_finite_sum (p : Parameters) (start : State p) (n : ℕ) :
    (∫⁻ y : ℕ → State p, occupationSkeletonCost p y n ∂skeletonLaw p start) =
      ∑ i : State p, aliveMass p start n i * ENNReal.ofReal (1 / exitRate p i) := by
  classical
  let A : Set (ℕ → State p) := {y | Preorder.frestrictLe n y ∈ avoidingPrefix p n}
  have hA : MeasurableSet A := (avoidingPrefix_measurable p n).preimage (by fun_prop)
  have hf : Measurable (fun i : State p => ENNReal.ofReal (1 / exitRate p i)) :=
    measurable_of_countable _
  calc
    _ = ∫⁻ (y : ℕ → State p) in A, ENNReal.ofReal (1 / exitRate p (y n))
        ∂skeletonLaw p start := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ A
      · have hpref : Preorder.frestrictLe n y ∈ avoidingPrefix p n := hy
        simp only [occupationSkeletonCost, if_pos hpref, Set.indicator_of_mem hy]
      · have hpref : ¬ Preorder.frestrictLe n y ∈ avoidingPrefix p n := hy
        simp only [occupationSkeletonCost, if_neg hpref, Set.indicator_of_notMem hy]
    _ = ∫⁻ i : State p, ENNReal.ofReal (1 / exitRate p i)
        ∂((skeletonLaw p start).restrict A).map (fun y => y n) :=
      (lintegral_map hf (measurable_pi_apply n)).symm
    _ = ∑ i : State p, ENNReal.ofReal (1 / exitRate p i) *
        (((skeletonLaw p start).restrict A).map (fun y => y n)) {i} :=
      lintegral_fintype _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Measure.map_apply (measurable_pi_apply n) (MeasurableSet.singleton i),
        Measure.restrict_apply ((MeasurableSet.singleton i).preimage (measurable_pi_apply n))]
      have he : (fun y : ℕ → State p => y n) ⁻¹' {i} ∩ A =
          {y : ℕ → State p | Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, A, Set.mem_setOf_eq]
        exact and_comm
      rw [he]
      change ENNReal.ofReal (1 / exitRate p i) * aliveMass p start n i = _
      exact mul_comm _ _

private theorem backward_payoff_target_zero (p : Parameters) (w : State p → ℝ≥0∞)
    (hw : w (targetState p) = 0) (n : ℕ) :
    backwardFinite (killedWeight p) w n (targetState p) = 0 := by
  cases n <;> simp [backwardFinite_zero_eq, backwardFinite_succ_eq, killedWeight, hw]

private theorem actual_initial_payoff (p : Parameters) (start : State p)
    (w : State p → ℝ≥0∞) (hw : w (targetState p) = 0) (n : ℕ) :
    (∑ i : State p, aliveMass p start 0 i * backwardFinite (killedWeight p) w n i) =
      backwardFinite (killedWeight p) w n start := by
  classical
  simp_rw [aliveMass_initial]
  by_cases hs : start = targetState p
  · simp [hs, backward_payoff_target_zero p w hw]
  · simp [hs]

private theorem actual_finite_payoff_pairing (p : Parameters) (start : State p)
    (w : State p → ℝ≥0∞) (hw : w (targetState p) = 0) (n : ℕ) :
    (∑ i : State p, aliveMass p start n i * w i) =
      backwardFinite (killedWeight p) w n start := by
  calc
    _ = ∑ i : State p, aliveMass p start n i * backwardFinite (killedWeight p) w 0 i := by
      simp only [backwardFinite_zero_eq]
    _ = ∑ i : State p, aliveMass p start 0 i * backwardFinite (killedWeight p) w (n+0) i :=
      finite_forward_backward_pairing (killedWeight p) w (aliveMass p start)
        (aliveMass_killed_recurrence p start) n 0
    _ = _ := by
      simp only [Nat.add_zero]
      exact actual_initial_payoff p start w hw n

private def occupationPayoff (p : Parameters) (i : State p) : ℝ≥0∞ :=
  if i = targetState p then 0 else ENNReal.ofReal (1 / exitRate p i)

private theorem occupation_cost_backward (p : Parameters) (start : State p) (n : ℕ) :
    (∫⁻ y : ℕ → State p, occupationSkeletonCost p y n ∂skeletonLaw p start) =
      backwardFinite (killedWeight p) (occupationPayoff p) n start := by
  rw [occupation_cost_finite_sum]
  calc
    _ = ∑ i : State p, aliveMass p start n i * occupationPayoff p i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hit : i = targetState p
      · subst i
        simp [aliveMass_target]
      · simp only [occupationPayoff, if_neg hit]
    _ = _ := actual_finite_payoff_pairing p start (occupationPayoff p)
      (by simp [occupationPayoff]) n

private theorem actual_mean_occupation_series (p : Parameters) (start : State p) :
    (∫⁻ ω : Sample p, firstHittingTime p ω ∂sampleLaw p start) =
      ∑' n : ℕ, backwardFinite (killedWeight p) (occupationPayoff p) n start := by
  rw [firstHittingTime_occupation_mean]
  exact tsum_congr fun n => occupation_cost_backward p start n

end
end CurieWeiss.Stochastic.CTMC
