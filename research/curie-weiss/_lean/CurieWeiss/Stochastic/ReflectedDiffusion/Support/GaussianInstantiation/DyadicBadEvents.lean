module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.IncrementTails

/-!
Private actual finite-horizon dyadic adjacent bad events. The dyadic sequence
law is the literal countable Gaussian construction. These are finite-event
bounds; no continuity or uniform-continuity conclusion is assumed.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem dyadic_adjacent_distance (n k : ℕ) :
    (nndist (dyadicTime (Nat.pair n (k+1))) (dyadicTime (Nat.pair n k)) : ℝ) =
      1 / (2 : ℝ) ^ n := by
  rw [coe_nndist, NNReal.dist_eq]
  simp only [dyadicTime_pair, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  have hd : ((k : ℝ)+1) / (2 : ℝ)^n - (k : ℝ) / (2 : ℝ)^n = 1 / (2 : ℝ)^n := by ring
  rw [hd, abs_of_nonneg (one_div_nonneg.mpr (pow_nonneg (by norm_num) n))]

private def adjacentBad (n k : ℕ) (r : ℝ) : Set (ℕ → ℝ) :=
  {x | r < ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖}

private theorem adjacentBad_measurable (n k : ℕ) (r : ℝ) : MeasurableSet (adjacentBad n k r) := by
  exact measurableSet_lt measurable_const
    (((measurable_pi_apply (X := fun _ : ℕ => ℝ) (Nat.pair n (k+1))).sub
      (measurable_pi_apply (X := fun _ : ℕ => ℝ) (Nat.pair n k))).norm)

private def dyadicBadEvent (T n : ℕ) (r : ℝ) : Set (ℕ → ℝ) :=
  ⋃ k ∈ Finset.range (T * 2^n), adjacentBad n k r

private theorem dyadicBadEvent_measurable (T n : ℕ) (r : ℝ) : MeasurableSet (dyadicBadEvent T n r) := by
  unfold dyadicBadEvent
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hk
  exact adjacentBad_measurable n k r

private theorem actual_adjacent_dyadic_tail (n k : ℕ) (r : ℝ) (hr : 0 < r) :
    gaussianSequenceLaw dyadicTime (adjacentBad n k r) ≤
      ENNReal.ofReal (standardFourthConstant * (1 / (2 : ℝ)^n)^2) /
        ENNReal.ofReal (r ^ (4 : ℕ)) := by
  have h := actual_pair_increment_tail dyadicTime (Nat.pair n (k+1)) (Nat.pair n k) r hr
  rw [dyadic_adjacent_distance] at h
  exact h

private theorem actual_dyadic_bad_union_bound (T n : ℕ) (r : ℝ) (hr : 0 < r) :
    gaussianSequenceLaw dyadicTime (dyadicBadEvent T n r) ≤
      ((T * 2^n : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (standardFourthConstant * (1 / (2 : ℝ)^n)^2) /
          ENNReal.ofReal (r ^ (4 : ℕ))) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (T * 2^n),
        gaussianSequenceLaw dyadicTime (adjacentBad n k r) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (T * 2^n),
        ENNReal.ofReal (standardFourthConstant * (1 / (2 : ℝ)^n)^2) /
          ENNReal.ofReal (r ^ (4 : ℕ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact actual_adjacent_dyadic_tail n k r hr
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
