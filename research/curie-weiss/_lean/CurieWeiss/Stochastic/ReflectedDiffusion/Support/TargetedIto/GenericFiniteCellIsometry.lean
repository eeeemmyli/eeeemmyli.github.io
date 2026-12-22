module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCellOrthogonality

/-! Exact finite-grid isometry for coefficients adapted to the WHOLE supplied
filtration. All cross moments are proved from Brownian past independence,
not from independence of weighted cells. Empty types/zero cells are retained. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem generic_filtered_finite_cells_isometry
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j,i<j → s i+u i≤s j)
    (H : ι → Ω → ℝ) (hHN : ∀ i,Measurable[F (s i)] (H i))
    (hHL2 : ∀ i,MemLp (H i) 2 μ) :
    MemLp (fun ω : Ω => ∑ i : ι,H i ω*(W ω (s i+u i)-W ω (s i))) 2 μ ∧
    (∫ ω : Ω,∑ i : ι,H i ω*(W ω (s i+u i)-W ω (s i)) ∂μ)=0 ∧
    (∫ ω : Ω,(∑ i : ι,H i ω*(W ω (s i+u i)-W ω (s i)))^2 ∂μ)=
      ∑ i : ι,(u i:ℝ)*(∫ ω : Ω,(H i ω)^2 ∂μ) := by
  classical
  let X : ι → Ω → ℝ := fun i w =>
    H i w * (W w (s i + u i) - W w (s i))
  have hX (i : ι) : MemLp (X i) 2 μ :=
    generic_filtered_cell_memLp_two μ F W hW (s i) (u i) (H i) (hHN i) (hHL2 i)
  have hsum : MemLp (fun w => ∑ i : ι, X i w) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hX i)
  have hprod (i j : ι) : Integrable (fun w => X i w * X j w) μ := by
    simpa only [Pi.mul_def] using (hX i).integrable_mul (hX j)
  have hcross (i j : ι) (hij : i ≠ j) :
      (∫ w, X i w * X j w ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (generic_filtered_two_cells_orthogonal μ F W hW (s i) (u i) (s j) (u j)
        (horder i j hij) (H i) (H j) (hHN i) (hHN j) (hHL2 i) (hHL2 j)).2
    · have he : (fun w => X i w * X j w) = (fun w => X j w * X i w) := by
        funext w
        exact mul_comm (X i w) (X j w)
      rw [he]
      exact (generic_filtered_two_cells_orthogonal μ F W hW (s j) (u j) (s i) (u i)
        (horder j i hji) (H j) (H i) (hHN j) (hHN i) (hHL2 j) (hHL2 i)).2
  have hrow (i : ι) : (∑ j : ι, ∫ w, X i w * X j w ∂μ) =
      ∫ w, (X i w)^2 ∂μ := by
    calc
      _ = ∫ w, X i w * X i w ∂μ := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact hcross i j (Ne.symm hji)
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = _ := by simp only [pow_two]
  change MemLp (fun w => ∑ i : ι, X i w) 2 μ ∧
    (∫ w, ∑ i : ι, X i w ∂μ) = 0 ∧
    (∫ w, (∑ i : ι, X i w)^2 ∂μ) = _
  refine ⟨hsum, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    exact generic_filtered_cell_mean μ F W hW (s i) (u i) (H i) (hHN i) (hHL2 i)
  · calc
      (∫ w, (∑ i : ι, X i w)^2 ∂μ) =
          ∫ w, ∑ i : ι, ∑ j : ι, X i w * X j w ∂μ := by
        congr 1
        funext w
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ∫ w, X i w * X j w ∂μ := by
        rw [integral_finsetSum _ (fun i _ =>
          integrable_finsetSum _ (fun j _ => hprod i j))]
        apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum _ (fun j _ => hprod i j)
      _ = ∑ i : ι, ∫ w, (X i w)^2 ∂μ := by
        exact Finset.sum_congr rfl (fun i _ => hrow i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact generic_filtered_cell_isometry μ F W hW (s i) (u i) (H i) (hHN i) (hHL2 i)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
