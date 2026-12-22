module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianOrthogonality

/-! Finite actual adapted sums: convergence, centering and the exact L2
isometry. Cross terms vanish by whole-past orthogonality, not independence
of the weighted cells. Empty index types and zero-length cells are allowed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_finite_cells_isometry
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i))
    (hH : ∀ i, MemLp
      (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    MemLp (fun w : C(ℝ≥0, ℝ) => ∑ i : ι,
      h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i))) 2 pathLaw ∧
    (∫ w : C(ℝ≥0, ℝ), ∑ i : ι,
      h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i)) ∂pathLaw) = 0 ∧
    (∫ w : C(ℝ≥0, ℝ), (∑ i : ι,
      h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i)))^2 ∂pathLaw) =
      ∑ i : ι, (u i : ℝ) * ∫ w : C(ℝ≥0, ℝ),
        h i (fun r : Set.Iic (s i) => w r.val)^2 ∂pathLaw := by
  classical
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  let X : ι → C(ℝ≥0, ℝ) → ℝ := fun i w =>
    h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i))
  have hX (i : ι) : MemLp (X i) 2 pathLaw :=
    actual_cell_memLp_two (s i) (u i) (h i) (hh i) (hH i)
  have hsum : MemLp (fun w => ∑ i : ι, X i w) 2 pathLaw :=
    memLp_finsetSum Finset.univ (fun i _ => hX i)
  have hprod (i j : ι) : Integrable (fun w => X i w * X j w) pathLaw := by
    simpa only [Pi.mul_def] using (hX i).integrable_mul (hX j)
  have hcross (i j : ι) (hij : i ≠ j) :
      (∫ w, X i w * X j w ∂pathLaw) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (actual_two_cells_orthogonal (s i) (u i) (s j) (u j)
        (horder i j hij) (h i) (hh i) (h j) (hh j) (hH i) (hH j)).2
    · have he : (fun w => X i w * X j w) = (fun w => X j w * X i w) := by
        funext w
        exact mul_comm (X i w) (X j w)
      rw [he]
      exact (actual_two_cells_orthogonal (s j) (u j) (s i) (u i)
        (horder j i hji) (h j) (hh j) (h i) (hh i) (hH j) (hH i)).2
  have hrow (i : ι) : (∑ j : ι, ∫ w, X i w * X j w ∂pathLaw) =
      ∫ w, (X i w)^2 ∂pathLaw := by
    calc
      _ = ∫ w, X i w * X i w ∂pathLaw := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact hcross i j (Ne.symm hji)
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = _ := by simp only [pow_two]
  change MemLp (fun w => ∑ i : ι, X i w) 2 pathLaw ∧
    (∫ w, ∑ i : ι, X i w ∂pathLaw) = 0 ∧
    (∫ w, (∑ i : ι, X i w)^2 ∂pathLaw) = _
  refine ⟨hsum, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    exact actual_cell_mean (s i) (u i) (h i) (hh i) (hH i)
  · calc
      (∫ w, (∑ i : ι, X i w)^2 ∂pathLaw) =
          ∫ w, ∑ i : ι, ∑ j : ι, X i w * X j w ∂pathLaw := by
        congr 1
        funext w
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ∫ w, X i w * X j w ∂pathLaw := by
        rw [integral_finsetSum _ (fun i _ =>
          integrable_finsetSum _ (fun j _ => hprod i j))]
        apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum _ (fun j _ => hprod i j)
      _ = ∑ i : ι, ∫ w, (X i w)^2 ∂pathLaw := by
        exact Finset.sum_congr rfl (fun i _ => hrow i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact actual_cell_isometry (s i) (u i) (h i) (hh i) (hH i)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
