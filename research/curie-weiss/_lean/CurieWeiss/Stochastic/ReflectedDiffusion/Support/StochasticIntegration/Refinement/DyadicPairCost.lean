module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicCommonRefinement
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.RefinedGridCost

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem dyadicProductTime_distance (T : ℝ≥0) (n r : ℕ) (a : Fin (2^n*2^r)) :
    dist (dyadicProductCoarseTime T n r a) (dyadicProductFineTime T n r a) ≤
      (dyadicStepWidth T n : ℝ) := by
  have ho := dyadicProductTime_order T n r a
  have hg := dyadic_refined_left_gap T n r (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have hg' : (dyadicProductFineTime T n r a).val ≤
      (dyadicProductCoarseTime T n r a).val + dyadicStepWidth T n := by
    simpa only [dyadicRefinedIndex,Prod.mk.eta,Equiv.apply_symm_apply,
      dyadicProductFineTime,dyadicProductCoarseTime] using hg
  have hor : ((dyadicProductCoarseTime T n r a).val : ℝ) ≤
      ((dyadicProductFineTime T n r a).val : ℝ) := by exact_mod_cast ho
  have hgr : ((dyadicProductFineTime T n r a).val : ℝ) ≤
      ((dyadicProductCoarseTime T n r a).val : ℝ) + (dyadicStepWidth T n : ℝ) := by exact_mod_cast hg'
  change |((dyadicProductCoarseTime T n r a).val : ℝ) -
    ((dyadicProductFineTime T n r a).val : ℝ)| ≤ (dyadicStepWidth T n : ℝ)
  rw [abs_of_nonpos (sub_nonpos.mpr hor)]
  linarith

private theorem dyadicProduct_total_width (T : ℝ≥0) (n r : ℕ) :
    (∑ _a : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ)) = (T : ℝ) := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : ((2^n*2^r : ℕ) : ℝ≥0)*dyadicStepWidth T (n+r) = T := by
    have hcast : ((2^n*2^r : ℕ) : ℝ≥0) = (2 : ℝ≥0)^(n+r) := by
      push_cast
      rw [pow_add]
    rw [hcast]
    unfold dyadicStepWidth
    rw [mul_comm, div_mul_cancel₀ _ (dyadicStepWidth_nonzero_denominator (n+r))]
  exact_mod_cast he

private theorem actual_dyadic_pair_cost (T : ℝ≥0)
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
      ‖actualDyadicStepLp T n h hh hH - actualDyadicStepLp T (n+r) h hh hH‖^2 ≤ (T : ℝ)*ε := by
  let H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ := fun t w => h t (fun q : Iic t.val => w q.val)
  have hm : ∀ t, Measurable (H t) := fun t =>
    (hh t).comp (Measurable.of_eval (fun q : Iic t.val => ContinuousMap.measurable_eval q.val))
  intro ε hε
  obtain ⟨δ,hδ,hcost⟩ := actual_refined_grid_L2_cost T H hm hcont C hC hbound ε hε
  refine ⟨δ,hδ,?_⟩
  intro n r hmesh
  have he := hcost
    (fun a : Fin (2^n*2^r) => (dyadicProductFineTime T n r a).val)
    (fun _ : Fin (2^n*2^r) => dyadicStepWidth T (n+r)) (dyadicProductGrid_order T n r)
    (fun a => transportedPastCoefficient _ _ (dyadicProductTime_order T n r a)
      (h (dyadicProductCoarseTime T n r a)))
    (fun a => h (dyadicProductFineTime T n r a))
    (fun a => transportedPastCoefficient_measurable _ _ _ _ (hh _)) (fun a => hh _)
    (fun a => transportedPastCoefficient_actual_memLp _ _ _ _ (hH _)) (fun a => hH _)
    (dyadicProductCoarseTime T n r) (dyadicProductFineTime T n r)
    (fun a => Filter.Eventually.of_forall (fun w => rfl))
    (fun a => Filter.Eventually.of_forall (fun w => rfl))
    (fun a => (dyadicProductTime_distance T n r a).trans_lt hmesh)
    (dyadicProduct_total_width T n r).le
  change ‖actualDyadicRefinedCoarseLp T n r h hh hH - actualDyadicFineProductLp T n r h hh hH‖^2 ≤ _ at he
  rw [actualDyadicRefinedCoarseLp_eq,actualDyadicFineProductLp_eq] at he
  exact he

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
