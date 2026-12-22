module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianFiniteSum
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual finite adapted sums as L2 equivalence classes. The literal toLp
construction has an AE characterization, not a false pointwise uniqueness
claim. No integral limit or Cauchy premise is introduced. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_toLp_norm_sq (f : C(ℝ≥0, ℝ) → ℝ) (hf : MemLp f 2 pathLaw) :
    ‖hf.toLp f‖^2 = ∫ w : C(ℝ≥0, ℝ), (f w)^2 ∂pathLaw := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with w hw
  simp only [real_inner_self_eq_norm_sq, hw, Real.norm_eq_abs, sq_abs]

private def actualStepLp
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i))
    (hH : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    Lp ℝ 2 pathLaw :=
  (actual_finite_cells_isometry s u horder h hh hH).1.toLp
    (fun w : C(ℝ≥0, ℝ) => ∑ i : ι,
      h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i)))

private theorem actualStepLp_ae
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i))
    (hH : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    (fun w : C(ℝ≥0, ℝ) => actualStepLp s u horder h hh hH w) =ᵐ[pathLaw]
      (fun w : C(ℝ≥0, ℝ) => ∑ i : ι,
        h i (fun r : Set.Iic (s i) => w r.val) * (w (s i + u i) - w (s i))) :=
  MemLp.coeFn_toLp _

private theorem actualStepLp_mean
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i))
    (hH : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ), actualStepLp s u horder h hh hH w ∂pathLaw) = 0 := by
  rw [integral_congr_ae (actualStepLp_ae s u horder h hh hH)]
  exact (actual_finite_cells_isometry s u horder h hh hH).2.1

private theorem actualStepLp_norm_sq
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i))
    (hH : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    ‖actualStepLp s u horder h hh hH‖^2 =
      ∑ i : ι, (u i : ℝ) * ∫ w : C(ℝ≥0, ℝ),
        h i (fun r : Set.Iic (s i) => w r.val)^2 ∂pathLaw := by
  unfold actualStepLp
  rw [actual_toLp_norm_sq]
  exact (actual_finite_cells_isometry s u horder h hh hH).2.2

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
