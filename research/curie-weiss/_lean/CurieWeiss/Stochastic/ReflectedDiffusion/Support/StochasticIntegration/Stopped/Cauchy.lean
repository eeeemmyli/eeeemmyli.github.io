module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.PairCost
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_stopped_dyadic_steps_cauchy (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      Continuous (fun t : Icc 0 T => h t (fun q : Iic t.val => w q.val)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T,
      |h t (fun q : Iic t.val => w q.val)| ≤ C) :
    CauchySeq (fun n : ℕ => actualStoppedDyadicStepLp T n τ hτ h hh hH) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let η : ℝ := ε^2 / (8*((T : ℝ)+1))
  let θ : ℝ := ε^2 / (8*(C^2+1))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hδcost⟩ := actual_stopped_dyadic_pair_cost T τ hτ h hh hH hcont C hC hbound η hη
  have hmesh : ∀ᶠ n : ℕ in atTop, (dyadicStepWidth T n : ℝ) < min δ θ :=
    (actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds (lt_min hδ hθ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmesh
  have hηcost : 2*(T : ℝ)*η < ε^2/2 := by
    have he : 2*(T : ℝ)*η = (2*(T : ℝ)*ε^2)/(8*((T : ℝ)+1)) := by dsimp [η]; ring
    rw [he, div_lt_iff₀ (by positivity : (0 : ℝ) < 8*((T : ℝ)+1))]
    nlinarith [sq_pos_of_pos hε, mul_nonneg T.coe_nonneg (sq_nonneg ε)]
  have hθcost : 2*C^2*θ < ε^2/2 := by
    have he : 2*C^2*θ = (2*C^2*ε^2)/(8*(C^2+1)) := by dsimp [θ]; ring
    rw [he, div_lt_iff₀ (by positivity : (0 : ℝ) < 8*(C^2+1))]
    nlinarith [sq_pos_of_pos hε, mul_nonneg (sq_nonneg C) (sq_nonneg ε)]
  have hordered (a b : ℕ) (ha : N ≤ a) (hab : a ≤ b) :
      dist (actualStoppedDyadicStepLp T a τ hτ h hh hH) (actualStoppedDyadicStepLp T b τ hτ h hh hH) < ε := by
    have hmesh := hN a ha
    have hc := hδcost a (b-a) (lt_of_lt_of_le hmesh (min_le_left _ _))
    have htail : 2*C^2*(dyadicStepWidth T a : ℝ) ≤ 2*C^2*θ :=
      mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hmesh (min_le_right _ _))) (by positivity)
    rw [Nat.add_sub_of_le hab] at hc
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (actualStoppedDyadicStepLp T a τ hτ h hh hH - actualStoppedDyadicStepLp T b τ hτ h hh hH)]
  refine ⟨N,?_⟩
  intro m hm n hn
  rcases le_total m n with hmn | hnm
  · exact hordered m n hm hmn
  · rw [dist_comm]
    exact hordered n m hn hnm

private theorem actual_stopped_dyadic_steps_limit_existsUnique (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      Continuous (fun t : Icc 0 T => h t (fun q : Iic t.val => w q.val)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T,
      |h t (fun q : Iic t.val => w q.val)| ≤ C) :
    ∃! Z : Lp ℝ 2 pathLaw,
      Tendsto (fun n : ℕ => actualStoppedDyadicStepLp T n τ hτ h hh hH) atTop (𝓝 Z) := by
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete
    (actual_stopped_dyadic_steps_cauchy T τ hτ h hh hH hcont C hC hbound)
  exact ⟨Z,hZ,fun Y hY => tendsto_nhds_unique hY hZ⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
