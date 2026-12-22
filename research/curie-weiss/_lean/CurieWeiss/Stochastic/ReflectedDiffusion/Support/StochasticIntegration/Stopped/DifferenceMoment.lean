module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.CommonRefinement
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawAdaptedSum

/-! Exact actual stopped dyadic L2 difference moment on the canonical
common grid. Coarse survival remains at its original coarse clock. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def actualStoppedCommonDifference (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (i : Fin (2^n*2^r)) (w : C(ℝ≥0, ℝ)) : ℝ :=
  strictStoppedValue (dyadicProductCoarseTime T n r i).val (τ w)
    (h (dyadicProductCoarseTime T n r i)
      (fun q : Iic (dyadicProductCoarseTime T n r i).val => w q.val)) -
  strictStoppedValue (dyadicProductFineTime T n r i).val (τ w)
    (h (dyadicProductFineTime T n r i)
      (fun q : Iic (dyadicProductFineTime T n r i).val => w q.val))

private theorem actual_stopped_dyadic_difference_moment (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    ‖actualStoppedDyadicStepLp T n τ hτ h hh hH -
      actualStoppedDyadicStepLp T (n+r) τ hτ h hh hH‖^2 =
    ∑ i : Fin (2^n*2^r), (dyadicStepWidth T (n+r) : ℝ) *
      ∫ w : C(ℝ≥0, ℝ), (actualStoppedCommonDifference T n r τ h i w)^2 ∂pathLaw := by
  let s : Fin (2^n*2^r) → ℝ≥0 := fun i => (dyadicProductFineTime T n r i).val
  let u : Fin (2^n*2^r) → ℝ≥0 := fun _ => dyadicStepWidth T (n+r)
  let D := actualStoppedCommonDifference T n r τ h
  have hDN (i : Fin (2^n*2^r)) : Measurable[actualBrownianNatural (s i)] (D i) := by
    letI : MeasurableSpace C(ℝ≥0, ℝ) := actualBrownianNatural (s i)
    have hc := actual_strict_stopped_coefficient_measurable_natural τ hτ
      (dyadicProductCoarseTime T n r i).val (h (dyadicProductCoarseTime T n r i)) (hh _)
    have hf := actual_strict_stopped_coefficient_measurable_natural τ hτ
      (dyadicProductFineTime T n r i).val (h (dyadicProductFineTime T n r i)) (hh _)
    have hcm := hc.mono (actualBrownianNatural.mono (dyadicProductTime_order T n r i)) le_rfl
    exact hcm.sub hf
  have hDL (i : Fin (2^n*2^r)) : MemLp (D i) 2 pathLaw :=
    (actual_strict_stopped_coefficient_memLp τ hτ (dyadicProductCoarseTime T n r i).val
      (h (dyadicProductCoarseTime T n r i)) (hH _)).sub
    (actual_strict_stopped_coefficient_memLp τ hτ (dyadicProductFineTime T n r i).val
      (h (dyadicProductFineTime T n r i)) (hH _))
  have hm := actualRawAdaptedSum_moments s u (dyadicProductGrid_order T n r) D hDN hDL
  have hfun : (fun w : C(ℝ≥0, ℝ) => actualStoppedDyadicSum T n τ h w -
      actualStoppedDyadicSum T (n+r) τ h w) = actualRawAdaptedSum s u D := by
    funext w
    rw [← actualStoppedDyadicSum_coarse_refinement T n r τ h w,
      ← actualStoppedDyadicSum_fine_reindex T n r τ h w, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (sub_mul _ _ _).symm
  unfold actualStoppedDyadicStepLp
  rw [← MemLp.toLp_sub, actual_toLp_norm_sq]
  calc
    _ = ∫ w : C(ℝ≥0, ℝ), (actualRawAdaptedSum s u D w)^2 ∂pathLaw := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun w => by
        change (actualStoppedDyadicSum T n τ h w - actualStoppedDyadicSum T (n+r) τ h w)^2 = _
        exact congrArg (fun x : ℝ => x^2) (congrFun hfun w))
    _ = _ := hm.2.2

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
