module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.QuadraticVariation.FiniteSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit

/-! Actual adapted weighted dyadic centered-square sums vanish in mean
square. No continuity of the coefficient paths is required, and no
quadratic-variation or independence conclusion is an input. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation GaussianInstantiation.Realization
noncomputable section

private def actualDyadicQVSum (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ i : Fin (2^n), h (dyadicLeft T n i)
    (fun q : Iic (dyadicLeft T n i).val => w q.val) *
    ((w ((dyadicLeft T n i).val + dyadicStepWidth T n) -
      w (dyadicLeft T n i).val)^2 - (dyadicStepWidth T n : ℝ))

private theorem actualDyadicQVSum_memLp_two (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    MemLp (actualDyadicQVSum T n h) 2 pathLaw :=
  (actual_finite_qv_cells_moments
    (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n) (actual_dyadic_grid_order T n)
    (fun i => h (dyadicLeft T n i)) (fun i => hh _) (fun i => hH _)).1

private theorem actualDyadicQVSum_mean (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ), actualDyadicQVSum T n h w ∂pathLaw) = 0 :=
  (actual_finite_qv_cells_moments
    (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n) (actual_dyadic_grid_order T n)
    (fun i => h (dyadicLeft T n i)) (fun i => hh _) (fun i => hH _)).2.1

private theorem actual_dyadic_squared_width_sum (T : ℝ≥0) (n : ℕ) :
    (∑ _i : Fin (2^n), (dyadicStepWidth T n : ℝ)^2) =
      (T : ℝ)*(dyadicStepWidth T n : ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : ((2^n : ℕ) : ℝ)*(dyadicStepWidth T n : ℝ) = (T : ℝ) := by
    have hn : (2 : ℝ≥0)^n * dyadicStepWidth T n = T := by
      unfold dyadicStepWidth
      rw [mul_comm,div_mul_cancel₀ _ (dyadicStepWidth_nonzero_denominator n)]
    exact_mod_cast hn
  calc
    _ = (((2^n : ℕ) : ℝ)*(dyadicStepWidth T n : ℝ))*(dyadicStepWidth T n : ℝ) := by ring
    _ = _ := by rw [he]

private theorem actualDyadicQVSum_second_moment_bound (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t, ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      |h t (fun q : Iic t.val => w q.val)| ≤ C) :
    (∫ w : C(ℝ≥0, ℝ), (actualDyadicQVSum T n h w)^2 ∂pathLaw) ≤
      2*(standardFourthConstant+1)*C^2*(T : ℝ)*(dyadicStepWidth T n : ℝ) := by
  have he := actual_finite_qv_cells_bounded_cost
    (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n) (actual_dyadic_grid_order T n)
    (fun i => h (dyadicLeft T n i)) (fun i => hh _) (fun i => hH _) C hC
    (fun i => hbound _)
  rw [actual_dyadic_squared_width_sum] at he
  simpa only [actualDyadicQVSum,mul_assoc] using he

private theorem actualDyadicQVSum_second_moment_tendsto_zero (T : ℝ≥0)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t, ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      |h t (fun q : Iic t.val => w q.val)| ≤ C) :
    Tendsto (fun n : ℕ => ∫ w : C(ℝ≥0, ℝ), (actualDyadicQVSum T n h w)^2 ∂pathLaw)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ =>
      (2*(standardFourthConstant+1)*C^2*(T : ℝ))*(dyadicStepWidth T n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2*(standardFourthConstant+1)*C^2*(T : ℝ))).mul
        (actual_dyadic_mesh_tendsto_zero T)
  apply squeeze_zero
    (fun n => integral_nonneg (fun w => sq_nonneg _))
    (fun n => actualDyadicQVSum_second_moment_bound T n h hh hH C hC hbound)
    hu

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
