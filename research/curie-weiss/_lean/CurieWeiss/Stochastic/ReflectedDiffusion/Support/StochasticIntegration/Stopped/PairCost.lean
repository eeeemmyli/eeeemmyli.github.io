module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.DifferenceMoment
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.StraddleIntegral
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.UniformMeanSquare
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicPairCost

/-! Actual stopped dyadic Cauchy cost. Only ORIGINAL coefficient paths are
continuous; stopped coefficient paths are never assumed continuous. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_stopped_common_coefficient_cost (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T,
      |h t (fun q : Iic t.val => w q.val)| ≤ C)
    (i : Fin (2^n*2^r)) :
    (∫ w : C(ℝ≥0, ℝ), (actualStoppedCommonDifference T n r τ h i w)^2 ∂pathLaw) ≤
      2*(∫ w : C(ℝ≥0, ℝ),
        (h (dyadicProductCoarseTime T n r i) (fun q => w q.val) -
         h (dyadicProductFineTime T n r i) (fun q => w q.val))^2 ∂pathLaw) +
      2*C^2*(∫ w : C(ℝ≥0, ℝ), actualStraddleIndicator T n r τ i w ∂pathLaw) := by
  have hD : MemLp (actualStoppedCommonDifference T n r τ h i) 2 pathLaw :=
    (actual_strict_stopped_coefficient_memLp τ hτ _ _ (hH (dyadicProductCoarseTime T n r i))).sub
      (actual_strict_stopped_coefficient_memLp τ hτ _ _ (hH (dyadicProductFineTime T n r i)))
  have hX : MemLp (fun w : C(ℝ≥0, ℝ) =>
      h (dyadicProductCoarseTime T n r i) (fun q => w q.val) -
      h (dyadicProductFineTime T n r i) (fun q => w q.val)) 2 pathLaw :=
    (hH (dyadicProductCoarseTime T n r i)).sub (hH (dyadicProductFineTime T n r i))
  have hI := actualStraddleIndicator_integrable T n r τ hτ i
  have hm := integral_mono_ae hD.integrable_sq
    ((hX.integrable_sq.const_mul 2).add (hI.const_mul (2*C^2))) (by
      filter_upwards [hbound] with w hw
      exact strictStoppedValue_square_cost _ _ (dyadicProductTime_order T n r i)
        (τ w) _ _ C hC (hw (dyadicProductFineTime T n r i)))
  change (∫ w : C(ℝ≥0, ℝ), (actualStoppedCommonDifference T n r τ h i w)^2 ∂pathLaw) ≤
      ∫ w : C(ℝ≥0, ℝ),
        2*(h (dyadicProductCoarseTime T n r i) (fun q => w q.val) -
           h (dyadicProductFineTime T n r i) (fun q => w q.val))^2 +
        (2*C^2)*actualStraddleIndicator T n r τ i w ∂pathLaw at hm
  rw [integral_add (hX.integrable_sq.const_mul 2) (hI.const_mul (2*C^2)),
    integral_const_mul,integral_const_mul] at hm
  exact hm

private theorem actual_stopped_dyadic_pair_cost (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      Continuous (fun t : Icc 0 T => h t (fun q : Iic t.val => w q.val)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T,
      |h t (fun q : Iic t.val => w q.val)| ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n r : ℕ,
      (dyadicStepWidth T n : ℝ) < δ →
      ‖actualStoppedDyadicStepLp T n τ hτ h hh hH -
        actualStoppedDyadicStepLp T (n+r) τ hτ h hh hH‖^2 ≤
        2*(T : ℝ)*ε + 2*C^2*(dyadicStepWidth T n : ℝ) := by
  let H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ := fun t w => h t (fun q : Iic t.val => w q.val)
  have hm : ∀ t, Measurable (H t) := fun t =>
    (hh t).comp (Measurable.of_eval (fun q : Iic t.val => ContinuousMap.measurable_eval q.val))
  intro ε hε
  obtain ⟨δ,hδ,hcost⟩ := actual_bounded_integrand_uniform_mean_square T H hm hcont C hC hbound ε hε
  refine ⟨δ,hδ,?_⟩
  intro n r hmesh
  let E : Fin (2^n*2^r) → ℝ := fun i => ∫ w : C(ℝ≥0, ℝ),
    (H (dyadicProductCoarseTime T n r i) w - H (dyadicProductFineTime T n r i) w)^2 ∂pathLaw
  let B : Fin (2^n*2^r) → ℝ := fun i =>
    ∫ w : C(ℝ≥0, ℝ), actualStraddleIndicator T n r τ i w ∂pathLaw
  have hE (i : Fin (2^n*2^r)) : E i ≤ ε :=
    (hcost _ _ ((dyadicProductTime_distance T n r i).trans_lt hmesh)).le
  have hEsum : (∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*E i) ≤ (T : ℝ)*ε := by
    calc
      _ ≤ ∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*ε := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hE i) (dyadicStepWidth T (n+r)).coe_nonneg
      _ = _ := by rw [← Finset.sum_mul, dyadicProduct_total_width]
  have hBsum : (∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*B i) ≤
      (dyadicStepWidth T n : ℝ) := actual_integrated_straddle_width T n r τ hτ
  rw [actual_stopped_dyadic_difference_moment]
  calc
    _ ≤ ∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*(2*E i + 2*C^2*B i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (actual_stopped_common_coefficient_cost T n r τ hτ h hH C hC hbound i)
        (dyadicStepWidth T (n+r)).coe_nonneg
    _ = 2*(∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*E i) +
        2*C^2*(∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)*B i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 2*((T : ℝ)*ε) + 2*C^2*(dyadicStepWidth T n : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hEsum (by norm_num))
        (mul_le_mul_of_nonneg_left hBsum (by positivity))
    _ = _ := by ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
