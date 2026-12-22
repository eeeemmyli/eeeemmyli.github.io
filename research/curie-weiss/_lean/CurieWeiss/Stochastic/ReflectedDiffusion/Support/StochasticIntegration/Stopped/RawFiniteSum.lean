module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawCoefficient
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianFiniteSum

/-! The canonical raw stopped finite sum. Arbitrary full-past factors are
obtained only inside its moment proof; the definition uses the original
strict stopping indicator directly. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def actualStoppedFiniteSum {ι : Type*} [Fintype ι]
    (s u : ι → ℝ≥0) (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (a : (i : ι) → (Iic (s i) → ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ i : ι, strictStoppedValue (s i) (τ w) (a i (fun r : Iic (s i) => w r.val)) *
    (w (s i + u i) - w (s i))

private theorem actualStoppedFiniteSum_moments
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (a : (i : ι) → (Iic (s i) → ℝ) → ℝ) (ha : ∀ i, Measurable (a i))
    (hA : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => a i (fun r : Iic (s i) => w r.val)) 2 pathLaw) :
    MemLp (actualStoppedFiniteSum s u τ a) 2 pathLaw ∧
    (∫ w : C(ℝ≥0, ℝ), actualStoppedFiniteSum s u τ a w ∂pathLaw) = 0 ∧
    (∫ w : C(ℝ≥0, ℝ), (actualStoppedFiniteSum s u τ a w)^2 ∂pathLaw) =
      ∑ i : ι, (u i : ℝ) * ∫ w : C(ℝ≥0, ℝ),
        (strictStoppedValue (s i) (τ w) (a i (fun r : Iic (s i) => w r.val)))^2 ∂pathLaw := by
  classical
  choose g hg hev hG using
    (fun i : ι => actual_strict_stopped_coefficient_factor τ hτ (s i) (a i) (ha i) (hA i))
  have he := actual_finite_cells_isometry s u horder g hg hG
  have hfun : actualStoppedFiniteSum s u τ a =
      (fun w : C(ℝ≥0, ℝ) => ∑ i : ι,
        g i (fun r : Iic (s i) => w r.val) * (w (s i + u i) - w (s i))) := by
    funext w
    apply Finset.sum_congr rfl
    intro i _
    rw [hev i w]
  rw [hfun]
  refine ⟨he.1,he.2.1,?_⟩
  rw [he.2.2]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    change (g i (fun r : Iic (s i) => w r.val))^2 =
      (strictStoppedValue (s i) (τ w) (a i (fun r : Iic (s i) => w r.val)))^2
    rw [hev i w])

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
