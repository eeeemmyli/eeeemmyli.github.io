module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianFiniteSum

/-! Exact difference isometry for actual adapted sums on a common ordered
partition. This is a genuine input to refinement/Cauchy proofs, not an
assumption of convergence or a constructed stochastic integral. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_common_grid_difference_isometry
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h g : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i)) (hg : ∀ i, Measurable (g i))
    (hH : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw)
    (hG : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => g i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ),
      ((∑ i : ι, h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i))) -
       (∑ i : ι, g i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i))))^2 ∂pathLaw) =
      ∑ i : ι, (u i : ℝ) * ∫ w : C(ℝ≥0, ℝ),
        (h i (fun r : Set.Iic (s i) => w r.val) - g i (fun r : Set.Iic (s i) => w r.val))^2 ∂pathLaw := by
  have hd : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) =>
      h i (fun r : Set.Iic (s i) => w r.val) - g i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw :=
    fun i => (hH i).sub (hG i)
  have hm : ∀ i, Measurable (fun v : Set.Iic (s i) → ℝ => h i v - g i v) :=
    fun i => (hh i).sub (hg i)
  have he := (actual_finite_cells_isometry s u horder
    (fun i v => h i v - g i v) hm hd).2.2
  simpa only [sub_mul, Finset.sum_sub_distrib] using he

private theorem actual_coefficient_refinement_two_cells
    (s u v : ℝ≥0) (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val)) 2 pathLaw) :
    ∃ g : (Set.Iic (s + u) → ℝ) → ℝ,
      Measurable g ∧
      MemLp (fun w : C(ℝ≥0, ℝ) => g (fun r : Set.Iic (s + u) => w r.val)) 2 pathLaw ∧
      (∀ w : C(ℝ≥0, ℝ), g (fun r : Set.Iic (s + u) => w r.val) =
        h (fun r : Set.Iic s => w r.val)) ∧
      (∀ w : C(ℝ≥0, ℝ),
        h (fun r : Set.Iic s => w r.val) * (w ((s + u) + v) - w s) =
        h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s) +
        g (fun r : Set.Iic (s + u) => w r.val) * (w ((s + u) + v) - w (s + u))) := by
  have hs : s ≤ s + u := le_add_of_nonneg_right (by positivity)
  let R : (Set.Iic (s + u) → ℝ) → (Set.Iic s → ℝ) :=
    fun z r => z ⟨r.val, le_trans r.property hs⟩
  have hR : Measurable R :=
    Measurable.of_eval (fun r => measurable_pi_apply (⟨r.val, le_trans r.property hs⟩ : Set.Iic (s + u)))
  refine ⟨h ∘ R, hh.comp hR, ?_, ?_, ?_⟩
  · exact hH
  · intro w
    rfl
  · intro w
    change h (fun r : Set.Iic s => w r.val) * (w ((s + u) + v) - w s) =
      h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s) +
      h (fun r : Set.Iic s => w r.val) * (w ((s + u) + v) - w (s + u))
    ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
