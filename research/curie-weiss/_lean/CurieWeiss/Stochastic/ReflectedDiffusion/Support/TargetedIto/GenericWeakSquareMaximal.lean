module

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

                                                                           
                                                                             
                                                                           
private theorem generic_discrete_L2_martingale_square_submartingale
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (M : ℕ → Ω → ℝ) (hM : Martingale M F μ) (hL2 : ∀ n,MemLp (M n) 2 μ) :
    Submartingale (fun n ω => (M n ω)^2) F μ := by
  apply submartingale_of_setIntegral_le
  · intro n
    exact (hM.stronglyMeasurable n).pow 2
  · intro n
    exact (hL2 n).integrable_sq
  · intro i j hij U hU
    have hPow : Integrable (fun ω : Ω => ‖M j ω‖^(2:ℝ)) μ := by
      simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using (hL2 j).integrable_sq
    have hJ := setIntegral_norm_condExp_rpow_le (μ:=μ) (m:=F i) (f:=M j)
      (p:=(2:ℝ)) (by norm_num) hU hPow
    have hJ' : (∫ ω in U,(μ[M j | F i] ω)^2 ∂μ)≤(∫ ω in U,(M j ω)^2 ∂μ) := by
      simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hJ
    calc
      (∫ ω in U,(M i ω)^2 ∂μ)=(∫ ω in U,(μ[M j | F i] ω)^2 ∂μ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hM.condExp_ae_eq hij)] with ω hω
        rw [hω]
      _ ≤ _ := hJ'

private theorem generic_discrete_L2_martingale_weak_square_maximal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (M : ℕ → Ω → ℝ) (hM : Martingale M F μ) (hL2 : ∀ n,MemLp (M n) 2 μ)
    (η : ℝ≥0) (N : ℕ) :
    (η:ℝ≥0∞)^2*μ {ω : Ω | (η:ℝ)^2≤
      (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun k => (M k ω)^2)}≤
      ENNReal.ofReal (∫ ω : Ω,(M N ω)^2 ∂μ) := by
  have hsub := generic_discrete_L2_martingale_square_submartingale μ F M hM hL2
  have hnn : (0:ℕ → Ω → ℝ)≤(fun n ω => (M n ω)^2) := fun n ω => sq_nonneg _
  have hmax := MeasureTheory.maximal_ineq hsub hnn (ε:=η^2) N
  have hInt : (∫ ω in {ω : Ω | (η:ℝ)^2≤
        (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun k => (M k ω)^2)},
        (M N ω)^2 ∂μ)≤(∫ ω : Ω,(M N ω)^2 ∂μ) :=
    setIntegral_le_integral (hL2 N).integrable_sq (Filter.Eventually.of_forall (fun ω => sq_nonneg _))
  have hmax' : (η:ℝ≥0∞)^2*μ {ω : Ω | (η:ℝ)^2≤
      (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun k => (M k ω)^2)}≤
      ENNReal.ofReal (∫ ω in {ω : Ω | (η:ℝ)^2≤
        (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun k => (M k ω)^2)},
        (M N ω)^2 ∂μ) := by
    simpa only [ENNReal.coe_pow,NNReal.coe_pow] using hmax
  exact hmax'.trans (ENNReal.ofReal_le_ofReal hInt)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
