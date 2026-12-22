module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericIncrementMoments

/-! Two actual generic filtered Brownian cells are orthogonal. Their WEIGHTED
products need not be independent. The past product has L1, obtained from
L2 times L2; no fourth-moment assumption is imposed on the coefficients. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem generic_filtered_two_cells_orthogonal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (s u t v : ℝ≥0) (horder : s+u≤t)
    (H K : Ω → ℝ) (hH : Measurable[F s] H) (hK : Measurable[F t] K)
    (hHL2 : MemLp H 2 μ) (hKL2 : MemLp K 2 μ) :
    Integrable (fun ω : Ω => (H ω*(W ω (s+u)-W ω s))*(K ω*(W ω (t+v)-W ω t))) μ ∧
      (∫ ω : Ω,(H ω*(W ω (s+u)-W ω s))*(K ω*(W ω (t+v)-W ω t)) ∂μ)=0 := by
  have hX := generic_filtered_cell_memLp_two μ F W hW s u H hH hHL2
  have hY := generic_filtered_cell_memLp_two μ F W hW t v K hK hKL2
  refine ⟨hX.integrable_mul hY,?_⟩
  have hst : s≤t := (le_add_of_nonneg_right zero_le).trans horder
  have hXNat : Measurable[F t] (fun ω : Ω => H ω*(W ω (s+u)-W ω s)) :=
    (hH.mono (F.mono hst) le_rfl).mul
      (((hW.adapted (s+u)).mono (F.mono horder) le_rfl).sub
        ((hW.adapted s).mono (F.mono hst) le_rfl))
  have hP : Measurable[F t] (fun ω : Ω => (H ω*(W ω (s+u)-W ω s))*K ω) := hXNat.mul hK
  have hPL1 : Integrable (fun ω : Ω => (H ω*(W ω (s+u)-W ω s))*K ω) μ :=
    hX.integrable_mul hKL2
  have he := generic_filtered_cell_mean_of_integrable μ F W hW t v
    (fun ω : Ω => (H ω*(W ω (s+u)-W ω s))*K ω) hP hPL1
  convert he using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => by ring)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
