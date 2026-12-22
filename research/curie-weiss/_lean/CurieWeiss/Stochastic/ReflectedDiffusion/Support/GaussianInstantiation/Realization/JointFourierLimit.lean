module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.PathLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Trigonometric

   
                                                                          
                                                                      
                                                                     
                                                                        
                                                   
  
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
noncomputable section

private def jointFourierTest {I : Type*} [Fintype I] (θ : I → ℝ) (z : I → ℝ) : ℂ :=
  Complex.exp (((∑ i : I, θ i * z i) : ℝ) * Complex.I)

private theorem jointFourierTest_continuous {I : Type*} [Fintype I] (θ : I → ℝ) :
    Continuous (jointFourierTest θ) := by
  unfold jointFourierTest
  fun_prop

private theorem jointFourierTest_norm {I : Type*} [Fintype I] (θ : I → ℝ) (z : I → ℝ) :
    ‖jointFourierTest θ z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem actual_joint_Fourier_integrals_tendsto {I : Type*} [Fintype I]
    (τ : I → ℝ≥0) (θ : I → ℝ) :
    Tendsto
      (fun n : ℕ => ∫ w : C(ℝ≥0, ℝ),
        jointFourierTest θ (fun i : I => w (dyadicFloorTime (τ i) n)) ∂pathLaw)
      atTop (𝓝 (∫ w : C(ℝ≥0, ℝ), jointFourierTest θ (fun i : I => w (τ i)) ∂pathLaw)) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hmeas : ∀ n : ℕ, Measurable
      (fun w : C(ℝ≥0, ℝ) => fun i : I => w (dyadicFloorTime (τ i) n)) := by
    intro n
    apply measurable_pi_lambda
    intro i
    exact path_eval_measurable _
  apply tendsto_integral_of_dominated_convergence (fun _ : C(ℝ≥0, ℝ) => (1 : ℝ))
  · intro n
    exact ((jointFourierTest_continuous θ).measurable.comp (hmeas n)).aestronglyMeasurable
  · exact integrable_const (1 : ℝ)
  · intro n
    exact Filter.Eventually.of_forall (fun w => (jointFourierTest_norm θ _).le)
  · apply Filter.Eventually.of_forall
    intro w
    have hv : Tendsto (fun n : ℕ => fun i : I => w (dyadicFloorTime (τ i) n))
        atTop (𝓝 (fun i : I => w (τ i))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hw : ContinuousAt (w : ℝ≥0 → ℝ) (τ i) := w.continuous.continuousAt
      exact hw.tendsto.comp (dyadicFloorTime_tendsto (τ i))
    exact (jointFourierTest_continuous θ).continuousAt.tendsto.comp hv

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
