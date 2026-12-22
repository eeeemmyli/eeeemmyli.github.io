module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedIntegralPastTest
import Mathlib.Probability.Martingale.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                                              
                                                              
                                                                           
                                                                         
private theorem generic_unstopped_solution_integral_martingale
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) :
    Martingale (fun t : ℝ≥0 => fun ω : Ω => I ω t) F μ := by
  refine ⟨fun t => (hSol.adaptedI t).stronglyMeasurable,?_⟩
  intro s T hst
  have hT := (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol T).2.1
  have hs := (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol s).2.1
  have hSets : ∀ U : Set Ω,MeasurableSet[F s] U → μ U<∞ →
      (∫ ω in U,I ω s ∂μ)=(∫ ω in U,I ω T ∂μ) := by
    intro U hU hFin
    let A : Ω → ℝ := U.indicator (fun _ => (1:ℝ))
    have hAN : Measurable[F s] A := measurable_const.indicator hU
    have hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤1 := by
      apply Filter.Eventually.of_forall
      intro ω
      dsimp only [A]
      by_cases hω : ω∈U <;> simp [hω]
    have hPast := (generic_unstopped_solution_integral_past_test μ F W hW p v X R I hSol
      s T hst A hAN 1 (by norm_num) hAB).2
    have hEq : (fun ω : Ω => A ω*(I ω T-I ω s))=
        U.indicator (fun ω => I ω T-I ω s) := by
      funext ω
      by_cases hω : ω∈U <;> simp [A,hω]
    rw [hEq,integral_indicator ((F.le s) U hU),integral_sub hT.integrableOn hs.integrableOn] at hPast
    linarith [hPast]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hT
    (fun U hU hFin => hs.integrableOn) hSets
    (hSol.adaptedI s).stronglyMeasurable.aestronglyMeasurable).symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
