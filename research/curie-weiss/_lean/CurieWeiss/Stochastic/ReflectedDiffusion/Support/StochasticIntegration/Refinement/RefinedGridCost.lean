module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.UniformMeanSquare
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StepLpDifference

/-! Actual quantitative common-refinement cost. The sampling equalities
are literal coefficient representations to be discharged by grid algebra;
no Cauchy conclusion or refinement identity is assumed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_refined_grid_L2_cost
    (T : ℝ≥0) (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hH : ∀ t, Measurable (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
      (h g : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
      (hh : ∀ i, Measurable (h i)) (hg : ∀ i, Measurable (g i))
      (hL : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw)
      (hR : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => g i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw)
      (r t : ι → Icc 0 T),
      (∀ i, (fun w : C(ℝ≥0, ℝ) => h i (fun q : Set.Iic (s i) => w q.val)) =ᵐ[pathLaw] H (r i)) →
      (∀ i, (fun w : C(ℝ≥0, ℝ) => g i (fun q : Set.Iic (s i) => w q.val)) =ᵐ[pathLaw] H (t i)) →
      (∀ i, dist (r i) (t i) < δ) →
      (∑ i : ι, (u i : ℝ)) ≤ (T : ℝ) →
      ‖actualStepLp s u horder h hh hL - actualStepLp s u horder g hg hR‖^2 ≤ (T : ℝ)*ε := by
  intro ε hε
  obtain ⟨δ,hδ,hδcost⟩ := actual_bounded_integrand_uniform_mean_square T H hH hcont C hC hbound ε hε
  refine ⟨δ,hδ,?_⟩
  intro ι _ _ s u horder h g hh hg hL hR r t hr ht hclose htotal
  rw [actualStepLp_difference_norm_sq]
  have hc (i : ι) :
      (∫ w : C(ℝ≥0, ℝ),
        (h i (fun q : Set.Iic (s i) => w q.val) - g i (fun q : Set.Iic (s i) => w q.val))^2 ∂pathLaw) ≤ ε := by
    have he : (∫ w : C(ℝ≥0, ℝ),
        (h i (fun q : Set.Iic (s i) => w q.val) - g i (fun q : Set.Iic (s i) => w q.val))^2 ∂pathLaw) =
        ∫ w : C(ℝ≥0, ℝ), (H (r i) w - H (t i) w)^2 ∂pathLaw := by
      apply integral_congr_ae
      filter_upwards [hr i, ht i] with w hwi hwt
      rw [hwi, hwt]
    rw [he]
    exact (hδcost (r i) (t i) (hclose i)).le
  calc
    _ ≤ ∑ i : ι, (u i : ℝ)*ε := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hc i) (u i).coe_nonneg
    _ = (∑ i : ι, (u i : ℝ))*ε := (Finset.sum_mul _ _ _).symm
    _ ≤ (T : ℝ)*ε := mul_le_mul_of_nonneg_right htotal hε.le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
