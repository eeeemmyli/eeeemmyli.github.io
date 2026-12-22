module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.QuadraticVariation.CenteredCells

/-! Orthogonality of two actual adapted centered-square Brownian cells. The products themselves need
not be independent. The earlier cell times the later coefficient is an
integrable function of the complete later past, independent of the later
centered increment. All L1 claims precede the expectation calculation. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_two_qv_cells_orthogonal
    (si ui sj uj : ℝ≥0) (horder : si + ui ≤ sj)
    (hi : (Set.Iic si → ℝ) → ℝ) (hhi : Measurable hi)
    (hj : (Set.Iic sj → ℝ) → ℝ) (hhj : Measurable hj)
    (hHi : MemLp (fun w : C(ℝ≥0, ℝ) => hi (fun r : Set.Iic si => w r.val)) 2 pathLaw)
    (hHj : MemLp (fun w : C(ℝ≥0, ℝ) => hj (fun r : Set.Iic sj => w r.val)) 2 pathLaw) :
    Integrable (fun w : C(ℝ≥0, ℝ) =>
      (hi (fun r : Set.Iic si => w r.val) * ((w (si + ui) - w si)^2 - (ui : ℝ))) *
      (hj (fun r : Set.Iic sj => w r.val) * ((w (sj + uj) - w sj)^2 - (uj : ℝ)))) pathLaw ∧
    (∫ w : C(ℝ≥0, ℝ),
      (hi (fun r : Set.Iic si => w r.val) * ((w (si + ui) - w si)^2 - (ui : ℝ))) *
      (hj (fun r : Set.Iic sj => w r.val) * ((w (sj + uj) - w sj)^2 - (uj : ℝ))) ∂pathLaw) = 0 := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hsi : si ≤ sj := by
    calc
      si ≤ si + ui := le_add_of_nonneg_right (by positivity)
      _ ≤ sj := horder
  let restrictPast : (Set.Iic sj → ℝ) → (Set.Iic si → ℝ) :=
    fun v r => v ⟨r.val, le_trans r.property hsi⟩
  have hr : Measurable restrictPast := by
    exact Measurable.of_eval (fun r =>
      measurable_pi_apply (⟨r.val, le_trans r.property hsi⟩ : Set.Iic sj))
  let K : (Set.Iic sj → ℝ) → ℝ := fun v =>
    (hi (restrictPast v) *
      ((v ⟨si + ui, horder⟩ - v ⟨si, hsi⟩)^2 - (ui : ℝ))) * hj v
  have hKm : Measurable K := by
    have hd : Measurable (fun v : Set.Iic sj → ℝ =>
        v ⟨si + ui, horder⟩ - v ⟨si, hsi⟩) :=
      (measurable_pi_apply (⟨si + ui, horder⟩ : Set.Iic sj)).sub
        (measurable_pi_apply (⟨si, hsi⟩ : Set.Iic sj))
    exact ((hhi.comp hr).mul ((hd.pow_const 2).sub_const (ui : ℝ))).mul hhj
  have hKint : Integrable
      (fun w : C(ℝ≥0, ℝ) => K (fun r : Set.Iic sj => w r.val)) pathLaw := by
    have hconv := (actual_qv_cell_memLp_two si ui hi hhi hHi).integrable_mul hHj
    simpa only [K, restrictPast, Pi.mul_def] using hconv
  have hind := actual_centered_square_past_indep sj uj K hKm
  have hDint : Integrable
      (fun w : C(ℝ≥0, ℝ) => (w (sj + uj) - w sj)^2 - (uj : ℝ)) pathLaw :=
    actual_centered_square_integrable sj uj
  have hprod := hind.integrable_mul hKint hDint
  have hmean := hind.integral_fun_mul_eq_mul_integral
    hKint.aestronglyMeasurable hDint.aestronglyMeasurable
  rw [actual_centered_square_mean sj uj, mul_zero] at hmean
  constructor
  · simpa only [K, restrictPast, Pi.mul_def, mul_assoc] using hprod
  · simpa only [K, restrictPast, mul_assoc] using hmean

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
