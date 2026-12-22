module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericL2MomentLimit
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

                                                                               
private theorem generic_three_term_square_integral_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Ω → ℝ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hC : MemLp C 2 μ) :
    (∫ ω : Ω,(A ω+B ω+C ω)^2 ∂μ)≤
      3*((∫ ω : Ω,(A ω)^2 ∂μ)+(∫ ω : Ω,(B ω)^2 ∂μ)+(∫ ω : Ω,(C ω)^2 ∂μ)) := by
  have hL : Integrable (fun ω : Ω => (A ω+B ω+C ω)^2) μ := ((hA.add hB).add hC).integrable_sq
  have hR : Integrable (fun ω : Ω => 3*((A ω)^2+(B ω)^2+(C ω)^2)) μ :=
    ((hA.integrable_sq.add hB.integrable_sq).add hC.integrable_sq).const_mul 3
  have h := integral_mono_ae hL hR (Filter.Eventually.of_forall (fun ω => by
    nlinarith [sq_nonneg (A ω-B ω),sq_nonneg (A ω-C ω),sq_nonneg (B ω-C ω)]))
  have hAB := integral_add hA.integrable_sq hB.integrable_sq
  change (∫ ω : Ω,(A ω)^2+(B ω)^2 ∂μ)=(∫ ω : Ω,(A ω)^2 ∂μ)+(∫ ω : Ω,(B ω)^2 ∂μ) at hAB
  have hABC := integral_add (hA.integrable_sq.add hB.integrable_sq) hC.integrable_sq
  change (∫ ω : Ω,(A ω)^2+(B ω)^2+(C ω)^2 ∂μ)=
    (∫ ω : Ω,(A ω)^2+(B ω)^2 ∂μ)+(∫ ω : Ω,(C ω)^2 ∂μ) at hABC
  rw [hAB] at hABC
  rw [integral_const_mul] at h
  exact h.trans_eq (congrArg (fun z : ℝ => 3*z) hABC)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
