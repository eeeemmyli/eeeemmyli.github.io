module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicCommonRefinement

/-! Strict internal stopping convention 1_{t<tau}. It is right-continuous,
not left-continuous. No endpoint-integral equivalence is claimed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section
open scoped Classical

private def strictStoppedValue (t : ℝ≥0) (τ : ℝ≥0∞) (a : ℝ) : ℝ :=
  if (t : ℝ≥0∞) < τ then a else 0

private theorem strictStoppedValue_difference (s t : ℝ≥0) (hst : s ≤ t)
    (τ : ℝ≥0∞) (a b : ℝ) :
    strictStoppedValue s τ a - strictStoppedValue t τ b =
      (if (s : ℝ≥0∞) < τ then a-b else 0) +
      (if (s : ℝ≥0∞) < τ ∧ τ ≤ (t : ℝ≥0∞) then b else 0) := by
  have hst' : (s : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast hst
  by_cases hs : (s : ℝ≥0∞) < τ
  · by_cases ht : (t : ℝ≥0∞) < τ
    · simp [strictStoppedValue, hs, ht, not_le.mpr ht]
    · have ht' : τ ≤ (t : ℝ≥0∞) := le_of_not_gt ht
      simp [strictStoppedValue, hs, ht, ht']
  · have ht : ¬ (t : ℝ≥0∞) < τ := fun ht => hs (hst'.trans_lt ht)
    simp [strictStoppedValue, hs, ht]

private theorem strictStoppedValue_square_cost (s t : ℝ≥0) (hst : s ≤ t)
    (τ : ℝ≥0∞) (a b C : ℝ) (hC : 0 ≤ C) (hb : |b| ≤ C) :
    (strictStoppedValue s τ a - strictStoppedValue t τ b)^2 ≤
      2*(a-b)^2 + 2*C^2*(if (s : ℝ≥0∞) < τ ∧ τ ≤ (t : ℝ≥0∞) then 1 else 0) := by
  have hst' : (s : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast hst
  have hb2 : b^2 ≤ C^2 := by
    have he := mul_self_le_mul_self (abs_nonneg b) hb
    simpa only [← pow_two, sq_abs] using he
  by_cases hs : (s : ℝ≥0∞) < τ
  · by_cases ht : (t : ℝ≥0∞) < τ
    · simp only [strictStoppedValue, hs, ht, not_le.mpr ht, and_false,
        if_true, if_false, mul_zero, add_zero]
      nlinarith [sq_nonneg (a-b)]
    · have ht' : τ ≤ (t : ℝ≥0∞) := le_of_not_gt ht
      simp only [strictStoppedValue, hs, ht, sub_zero, ht', and_self,
        if_true, if_false, mul_one]
      nlinarith [sq_nonneg (a-2*b)]
  · have ht : ¬ (t : ℝ≥0∞) < τ := fun ht => hs (hst'.trans_lt ht)
    simp only [strictStoppedValue, if_neg hs, if_neg ht, sub_self, zero_pow, hs,
      false_and, if_false, mul_zero, add_zero]
    nlinarith [sq_nonneg (a-b)]

private theorem actual_strict_stopped_grid_difference (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (A B : Fin (2^n*2^r) → C(ℝ≥0, ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    (∑ i : Fin (2^n*2^r),
      strictStoppedValue (dyadicProductCoarseTime T n r i).val (τ w) (A i w) *
        (w ((dyadicProductFineTime T n r i).val + dyadicStepWidth T (n+r)) -
          w (dyadicProductFineTime T n r i).val)) -
    (∑ i : Fin (2^n*2^r),
      strictStoppedValue (dyadicProductFineTime T n r i).val (τ w) (B i w) *
        (w ((dyadicProductFineTime T n r i).val + dyadicStepWidth T (n+r)) -
          w (dyadicProductFineTime T n r i).val)) =
    ∑ i : Fin (2^n*2^r),
      ((if ((dyadicProductCoarseTime T n r i).val : ℝ≥0∞) < τ w then A i w-B i w else 0) +
       (if ((dyadicProductCoarseTime T n r i).val : ℝ≥0∞) < τ w ∧
         τ w ≤ ((dyadicProductFineTime T n r i).val : ℝ≥0∞) then B i w else 0)) *
        (w ((dyadicProductFineTime T n r i).val + dyadicStepWidth T (n+r)) -
          w (dyadicProductFineTime T n r i).val) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul, strictStoppedValue_difference _ _ (dyadicProductTime_order T n r i)]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
