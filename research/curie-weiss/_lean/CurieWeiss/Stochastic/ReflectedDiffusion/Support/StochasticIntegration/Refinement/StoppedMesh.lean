module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicCommonRefinement

/-! Canonical dyadic straddling-cell width bound. The stopping level may
be infinite; no distribution, atomlessness, hitting or stopping premise
is needed for this pathwise geometric inequality. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section
open scoped Classical

private def dyadicCoarseStraddle (T : ℝ≥0) (n : ℕ) (τ : ℝ≥0∞) (i : Fin (2^n)) : Prop :=
  ((dyadicLeft T n i).val : ℝ≥0∞) < τ ∧
    τ ≤ ((dyadicLeft T n i).val + dyadicStepWidth T n : ℝ≥0)

private theorem dyadicCoarseStraddle_unique (T : ℝ≥0) (n : ℕ) (τ : ℝ≥0∞)
    (i j : Fin (2^n)) (hi : dyadicCoarseStraddle T n τ i)
    (hj : dyadicCoarseStraddle T n τ j) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · have ho : (((dyadicLeft T n i).val + dyadicStepWidth T n : ℝ≥0) : ℝ≥0∞) ≤
        ((dyadicLeft T n j).val : ℝ≥0∞) := by
      exact_mod_cast actual_dyadic_grid_order T n i j hij
    exact (not_lt_of_ge (hi.2.trans ho)) hj.1
  · have ho : (((dyadicLeft T n j).val + dyadicStepWidth T n : ℝ≥0) : ℝ≥0∞) ≤
        ((dyadicLeft T n i).val : ℝ≥0∞) := by
      exact_mod_cast actual_dyadic_grid_order T n j i hji
    exact (not_lt_of_ge (hj.2.trans ho)) hi.1

private theorem actual_dyadic_coarse_straddle_width (T : ℝ≥0) (n : ℕ) (τ : ℝ≥0∞) :
    (∑ i : Fin (2^n), if dyadicCoarseStraddle T n τ i then
      (dyadicStepWidth T n : ℝ) else 0) ≤ (dyadicStepWidth T n : ℝ) := by
  classical
  by_cases hex : ∃ i : Fin (2^n), dyadicCoarseStraddle T n τ i
  · obtain ⟨i,hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · simp only [if_pos hi, le_refl]
    · intro j _ hji
      have hj : ¬ dyadicCoarseStraddle T n τ j := by
        intro hj
        exact hji (dyadicCoarseStraddle_unique T n τ j i hj hi)
      simp only [if_neg hj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  · have hn : ∀ i : Fin (2^n), ¬ dyadicCoarseStraddle T n τ i := by
      intro i hi
      exact hex ⟨i,hi⟩
    simp only [if_neg (hn _), Finset.sum_const_zero]
    exact (dyadicStepWidth T n).coe_nonneg

private theorem actual_dyadic_grouped_straddle_width (T : ℝ≥0) (n r : ℕ) (τ : ℝ≥0∞) :
    (∑ i : Fin (2^n), ∑ j : Fin (2^r),
      if ((dyadicLeft T n i).val : ℝ≥0∞) < τ ∧
        τ ≤ ((dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val : ℝ≥0∞)
      then (dyadicStepWidth T (n+r) : ℝ) else 0) ≤ (dyadicStepWidth T n : ℝ) := by
  classical
  have hrow (i : Fin (2^n)) :
      (∑ j : Fin (2^r),
        if ((dyadicLeft T n i).val : ℝ≥0∞) < τ ∧
          τ ≤ ((dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val : ℝ≥0∞)
        then (dyadicStepWidth T (n+r) : ℝ) else 0) ≤
      if dyadicCoarseStraddle T n τ i then (dyadicStepWidth T n : ℝ) else 0 := by
    have himp (j : Fin (2^r))
        (hj : ((dyadicLeft T n i).val : ℝ≥0∞) < τ ∧
          τ ≤ ((dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val : ℝ≥0∞)) :
        dyadicCoarseStraddle T n τ i := by
      refine ⟨hj.1, hj.2.trans ?_⟩
      exact_mod_cast dyadic_refined_left_gap T n r i j
    by_cases hc : dyadicCoarseStraddle T n τ i
    · rw [if_pos hc]
      calc
        _ ≤ ∑ _j : Fin (2^r), (dyadicStepWidth T (n+r) : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact le_refl _
          · exact (dyadicStepWidth T (n+r)).coe_nonneg
        _ = (dyadicStepWidth T n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have he := dyadic_width_refinement T n r
          exact_mod_cast he
    · rw [if_neg hc]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j _
      have hj : ¬ (((dyadicLeft T n i).val : ℝ≥0∞) < τ ∧
          τ ≤ ((dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val : ℝ≥0∞)) :=
        fun hj => hc (himp j hj)
      rw [if_neg hj]
  exact (Finset.sum_le_sum (fun i _ => hrow i)).trans
    (actual_dyadic_coarse_straddle_width T n τ)

private theorem actual_dyadic_flat_straddle_width (T : ℝ≥0) (n r : ℕ) (τ : ℝ≥0∞) :
    (∑ a : Fin (2^n*2^r),
      if ((dyadicProductCoarseTime T n r a).val : ℝ≥0∞) < τ ∧
        τ ≤ ((dyadicProductFineTime T n r a).val : ℝ≥0∞)
      then (dyadicStepWidth T (n+r) : ℝ) else 0) ≤ (dyadicStepWidth T n : ℝ) := by
  classical
  have he : (∑ a : Fin (2^n*2^r),
      if ((dyadicProductCoarseTime T n r a).val : ℝ≥0∞) < τ ∧
        τ ≤ ((dyadicProductFineTime T n r a).val : ℝ≥0∞)
      then (dyadicStepWidth T (n+r) : ℝ) else 0) =
      ∑ p : Fin (2^n) × Fin (2^r),
      if ((dyadicLeft T n p.1).val : ℝ≥0∞) < τ ∧
        τ ≤ ((dyadicLeft T (n+r) (dyadicRefinedIndex n r p.1 p.2)).val : ℝ≥0∞)
      then (dyadicStepWidth T (n+r) : ℝ) else 0 := by
    symm
    apply Fintype.sum_equiv finProdFinEquiv
    intro p
    simp only [dyadicProductCoarseTime, dyadicProductFineTime,
      Equiv.symm_apply_apply, dyadicRefinedIndex, Prod.mk.eta]
  rw [he, Fintype.sum_prod_type]
  exact actual_dyadic_grouped_straddle_width T n r τ

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
