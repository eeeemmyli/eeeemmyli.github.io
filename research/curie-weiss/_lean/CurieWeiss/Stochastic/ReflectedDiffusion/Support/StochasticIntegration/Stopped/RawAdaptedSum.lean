module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawCoefficient
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianFiniteSum

/-! Elementary isometry for canonical RAW natural-adapted coefficients.
Full-past factors are proof witnesses only. This is required for a coarse
stopping indicator carried to a later fine-grid left endpoint. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def actualRawAdaptedSum {ι : Type*} [Fintype ι]
    (s u : ι → ℝ≥0) (F : ι → C(ℝ≥0, ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ i : ι, F i w * (w (s i + u i) - w (s i))

private theorem actualRawAdaptedSum_moments
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (F : ι → C(ℝ≥0, ℝ) → ℝ)
    (hF : ∀ i, Measurable[actualBrownianNatural (s i)] (F i))
    (hFL2 : ∀ i, MemLp (F i) 2 pathLaw) :
    MemLp (actualRawAdaptedSum s u F) 2 pathLaw ∧
    (∫ w : C(ℝ≥0, ℝ), actualRawAdaptedSum s u F w ∂pathLaw) = 0 ∧
    (∫ w : C(ℝ≥0, ℝ), (actualRawAdaptedSum s u F w)^2 ∂pathLaw) =
      ∑ i : ι, (u i : ℝ) * ∫ w : C(ℝ≥0, ℝ), (F i w)^2 ∂pathLaw := by
  classical
  have hfactor (i : ι) : ∃ g : (Iic (s i) → ℝ) → ℝ,
      Measurable g ∧ F i = g ∘ (fun w : C(ℝ≥0, ℝ) => fun q : Iic (s i) => w q.val) := by
    have hm := hF i
    rw [actualBrownianNatural_eq_comap] at hm
    exact hm.exists_eq_measurable_comp
  choose g hg he using hfactor
  have hev (i : ι) (w : C(ℝ≥0, ℝ)) : g i (fun q : Iic (s i) => w q.val) = F i w :=
    (congrFun (he i) w).symm
  have hG (i : ι) : MemLp
      (fun w : C(ℝ≥0, ℝ) => g i (fun q : Iic (s i) => w q.val)) 2 pathLaw := by
    have hf : (fun w : C(ℝ≥0, ℝ) => g i (fun q : Iic (s i) => w q.val)) = F i := funext (hev i)
    rw [hf]
    exact hFL2 i
  have hm := actual_finite_cells_isometry s u horder g hg hG
  have hfun : actualRawAdaptedSum s u F =
      (fun w : C(ℝ≥0, ℝ) => ∑ i : ι, g i (fun q : Iic (s i) => w q.val) *
        (w (s i + u i) - w (s i))) := by
    funext w
    apply Finset.sum_congr rfl
    intro i _
    rw [hev i w]
  rw [hfun]
  refine ⟨hm.1,hm.2.1,?_⟩
  rw [hm.2.2]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    change (g i (fun q : Iic (s i) => w q.val))^2 = (F i w)^2
    rw [hev i w])

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
