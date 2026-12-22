module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicBlockRefinement
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.CoefficientTransport

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def dyadicProductFineTime (T : ℝ≥0) (n r : ℕ) (a : Fin (2^n*2^r)) : Icc 0 T :=
  dyadicLeft T (n+r) (Fin.cast (pow_add 2 n r).symm a)

private def dyadicProductCoarseTime (T : ℝ≥0) (n r : ℕ) (a : Fin (2^n*2^r)) : Icc 0 T :=
  dyadicLeft T n (finProdFinEquiv.symm a).1

private theorem dyadicProductTime_order (T : ℝ≥0) (n r : ℕ) (a : Fin (2^n*2^r)) :
    (dyadicProductCoarseTime T n r a).val ≤ (dyadicProductFineTime T n r a).val := by
  have he := dyadic_refined_left_order T n r (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  simpa only [dyadicRefinedIndex, Prod.mk.eta, Equiv.apply_symm_apply,
    dyadicProductCoarseTime, dyadicProductFineTime] using he

private theorem dyadicProductGrid_order (T : ℝ≥0) (n r : ℕ)
    (a b : Fin (2^n*2^r)) (hab : a < b) :
    (dyadicProductFineTime T n r a).val + dyadicStepWidth T (n+r) ≤
      (dyadicProductFineTime T n r b).val := by
  exact actual_dyadic_grid_order T (n+r)
    (Fin.cast (pow_add 2 n r).symm a) (Fin.cast (pow_add 2 n r).symm b) hab

private def actualDyadicRefinedCoarseLp (T : ℝ≥0) (n r : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    Lp ℝ 2 pathLaw :=
  actualStepLp (fun a : Fin (2^n*2^r) => (dyadicProductFineTime T n r a).val)
    (fun _ : Fin (2^n*2^r) => dyadicStepWidth T (n+r)) (dyadicProductGrid_order T n r)
    (fun a => transportedPastCoefficient _ _ (dyadicProductTime_order T n r a)
      (h (dyadicProductCoarseTime T n r a)))
    (fun a => transportedPastCoefficient_measurable _ _ _ _ (hh _))
    (fun a => transportedPastCoefficient_actual_memLp _ _ _ _ (hH _))

private theorem actualDyadicRefinedCoarseLp_eq (T : ℝ≥0) (n r : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    actualDyadicRefinedCoarseLp T n r h hh hH = actualDyadicStepLp T n h hh hH := by
  apply Lp.ext
  have hf := actualStepLp_ae
    (fun a : Fin (2^n*2^r) => (dyadicProductFineTime T n r a).val)
    (fun _ : Fin (2^n*2^r) => dyadicStepWidth T (n+r)) (dyadicProductGrid_order T n r)
    (fun a => transportedPastCoefficient _ _ (dyadicProductTime_order T n r a)
      (h (dyadicProductCoarseTime T n r a)))
    (fun a => transportedPastCoefficient_measurable _ _ _ _ (hh _))
    (fun a => transportedPastCoefficient_actual_memLp _ _ _ _ (hH _))
  have hc := actualDyadicStepLp_ae T n h hh hH
  filter_upwards [hf,hc] with w hfw hcw
  change actualDyadicRefinedCoarseLp T n r h hh hH w = actualDyadicStepLp T n h hh hH w
  unfold actualDyadicRefinedCoarseLp
  rw [hfw,hcw]
  simp only [transportedPastCoefficient_actual_eval]
  change (∑ a : Fin (2^n*2^r), h (dyadicLeft T n (finProdFinEquiv.symm a).1)
    (fun q : Iic (dyadicLeft T n (finProdFinEquiv.symm a).1).val => w q.val) *
    (w ((a.val : ℝ≥0)*dyadicStepWidth T (n+r) + dyadicStepWidth T (n+r)) -
      w ((a.val : ℝ≥0)*dyadicStepWidth T (n+r)))) = _
  have he := actual_dyadic_block_refinement T n r
    (fun i w => h (dyadicLeft T n i) (fun q : Iic (dyadicLeft T n i).val => w q.val)) w
  convert he using 1
  apply Finset.sum_congr rfl
  intro a _
  have ht : (a.val : ℝ≥0)*dyadicStepWidth T (n+r) + dyadicStepWidth T (n+r) =
      ((a.val+1 : ℕ) : ℝ≥0)*dyadicStepWidth T (n+r) := by
    push_cast
    ring
  rw [ht]


private def actualDyadicFineProductLp (T : ℝ≥0) (n r : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    Lp ℝ 2 pathLaw :=
  actualStepLp (fun a : Fin (2^n*2^r) => (dyadicProductFineTime T n r a).val)
    (fun _ : Fin (2^n*2^r) => dyadicStepWidth T (n+r)) (dyadicProductGrid_order T n r)
    (fun a => h (dyadicProductFineTime T n r a))
    (fun a => hh _) (fun a => hH _)

private theorem actualDyadicFineProductLp_eq (T : ℝ≥0) (n r : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    actualDyadicFineProductLp T n r h hh hH = actualDyadicStepLp T (n+r) h hh hH := by
  apply Lp.ext
  have hf := actualStepLp_ae
    (fun a : Fin (2^n*2^r) => (dyadicProductFineTime T n r a).val)
    (fun _ : Fin (2^n*2^r) => dyadicStepWidth T (n+r)) (dyadicProductGrid_order T n r)
    (fun a => h (dyadicProductFineTime T n r a)) (fun a => hh _) (fun a => hH _)
  have hc := actualDyadicStepLp_ae T (n+r) h hh hH
  filter_upwards [hf,hc] with w hfw hcw
  change actualDyadicFineProductLp T n r h hh hH w = actualDyadicStepLp T (n+r) h hh hH w
  unfold actualDyadicFineProductLp
  rw [hfw,hcw]
  apply Fintype.sum_equiv (finCongr (pow_add 2 n r).symm)
  intro a
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
