module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.OccupationPayoff
import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.Integrability
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
Private actual expectation resolvent. The expectation is defined from the
approved first-hit random variable under its actual sample law. It is not
defined by a Green formula. No full physical-time restart is presumed.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private def actualMean (p : Parameters) (i : State p) : ℝ≥0∞ :=
  ∫⁻ ω : Sample p, firstHittingTime p ω ∂sampleLaw p i

private theorem actualMean_finite (p : Parameters) (i : State p) : actualMean p i ≠ ∞ :=
  (firstHittingTime_has_finite_mean p i).ne

private theorem actualMean_series (p : Parameters) (i : State p) :
    actualMean p i = ∑' n : ℕ, backwardFinite (killedWeight p) (occupationPayoff p) n i :=
  actual_mean_occupation_series p i

private theorem actualMean_target_zero (p : Parameters) : actualMean p (targetState p) = 0 := by
  rw [actualMean_series]
  have hz : ∀ n : ℕ,
      backwardFinite (killedWeight p) (occupationPayoff p) n (targetState p) = 0 :=
    backward_payoff_target_zero p (occupationPayoff p) (by simp [occupationPayoff])
  simp only [hz, tsum_zero]

private theorem actualMean_resolvent (p : Parameters) (i : State p) :
    actualMean p i = occupationPayoff p i +
      ∑ j : State p, killedWeight p i j * actualMean p j := by
  calc
    _ = ∑' n : ℕ, backwardFinite (killedWeight p) (occupationPayoff p) n i :=
      actualMean_series p i
    _ = occupationPayoff p i + ∑' n : ℕ,
        backwardFinite (killedWeight p) (occupationPayoff p) (n+1) i := by
      rw [tsum_eq_zero_add' CompleteLattice.summable, backwardFinite_zero_eq]
    _ = occupationPayoff p i + ∑' n : ℕ,
        ∑ j : State p, killedWeight p i j * backwardFinite (killedWeight p) (occupationPayoff p) n j := by
      congr 1
    _ = occupationPayoff p i + ∑ j : State p, ∑' n : ℕ,
        killedWeight p i j * backwardFinite (killedWeight p) (occupationPayoff p) n j := by
      congr 1
      simpa only [tsum_fintype] using
        (tsum_comm (f := fun n : ℕ => fun j : State p =>
          killedWeight p i j * backwardFinite (killedWeight p) (occupationPayoff p) n j))
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [ENNReal.tsum_mul_left, actualMean_series]

private theorem occupationPayoff_finite (p : Parameters) (i : State p) : occupationPayoff p i ≠ ∞ := by
  unfold occupationPayoff
  split_ifs <;> simp

private theorem killedWeight_finite (p : Parameters) (i j : State p) : killedWeight p i j ≠ ∞ := by
  unfold killedWeight
  split_ifs <;> simp

private def actualMeanReal (p : Parameters) (i : State p) : ℝ :=
  ∫ ω : Sample p, (firstHittingTime p ω).toReal ∂sampleLaw p i

private theorem actualMeanReal_eq_toReal (p : Parameters) (i : State p) :
    actualMeanReal p i = (actualMean p i).toReal :=
  integral_toReal (firstHittingTime_measurable p).aemeasurable (firstHittingTime_finite_ae p i)

private theorem actualMeanReal_target_zero (p : Parameters) : actualMeanReal p (targetState p) = 0 := by
  rw [actualMeanReal_eq_toReal, actualMean_target_zero]
  rfl

private theorem actualMeanReal_killed_first_step (p : Parameters) (i : State p) :
    actualMeanReal p i = (occupationPayoff p i).toReal +
      ∑ j : State p, (killedWeight p i j).toReal * actualMeanReal p j := by
  have hterms : ∀ j : State p, killedWeight p i j * actualMean p j ≠ ∞ :=
    fun j => ENNReal.mul_ne_top (killedWeight_finite p i j) (actualMean_finite p j)
  have he := congrArg ENNReal.toReal (actualMean_resolvent p i)
  rw [ENNReal.toReal_add (occupationPayoff_finite p i) (ENNReal.sum_ne_top.mpr (fun j hj => hterms j)),
    ENNReal.toReal_sum (fun j hj => hterms j)] at he
  simp_rw [ENNReal.toReal_mul] at he
  simpa only [actualMeanReal_eq_toReal] using he

private theorem actualMeanReal_first_step (p : Parameters) (i : State p)
    (hi : i ≠ targetState p) :
    actualMeanReal p i = 1 / exitRate p i +
      ∑ j : State p, embeddedWeight p i j * actualMeanReal p j := by
  rw [actualMeanReal_killed_first_step]
  have hw : (occupationPayoff p i).toReal = 1 / exitRate p i := by
    rw [occupationPayoff, if_neg hi]
    exact ENNReal.toReal_ofReal (one_div_nonneg.mpr (exitRate_pos_le p i).1.le)
  rw [hw]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hit : j = targetState p
  · subst j
    simp [killedWeight, actualMeanReal_target_zero]
  · simp only [killedWeight, hi, hit, false_or, if_false]
    rw [ENNReal.toReal_ofReal (embeddedWeight_nonneg p i j)]

end
end CurieWeiss.Stochastic.CTMC
