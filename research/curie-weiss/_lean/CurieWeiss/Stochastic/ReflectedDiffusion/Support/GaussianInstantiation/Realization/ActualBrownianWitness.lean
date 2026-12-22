module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.JointLaws.ActualReadFourier
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.JointFourierLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.JointCovarianceLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.FiniteFourierExtensionality
import Mathlib.Probability.BrownianMotion.Basic

   
                                                                         
                                                                        
                                                                     
                                                           
  
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
open JointLaws
noncomputable section

private theorem actual_real_time_joint_fourier {I : Type*} [Fintype I]
    (τ : I → ℝ≥0) (θ : I → ℝ) :
    (∫ w : C(ℝ≥0, ℝ), Complex.exp (((∑ i : I, θ i*w (τ i)) : ℝ)*Complex.I) ∂pathLaw) =
      Complex.exp (-((∑ i : I, ∑ j : I,
        θ i*θ j*min (τ i : ℝ) (τ j : ℝ)) : ℂ)/2) := by
  have hactual := actual_joint_Fourier_integrals_tendsto τ θ
  have hphase : Tendsto (fun n : ℕ => Complex.exp
      (-((∑ i : I, ∑ j : I, θ i*θ j*
        min (dyadicFloorTime (τ i) n : ℝ) (dyadicFloorTime (τ j) n : ℝ)) : ℂ)/2))
      atTop (𝓝 (∫ w : C(ℝ≥0, ℝ),
        Complex.exp (((∑ i : I, θ i*w (τ i)) : ℝ)*Complex.I) ∂pathLaw)) := by
    simpa only [jointFourierTest, actual_path_dyadic_floor_fourier] using hactual
  exact tendsto_nhds_unique hphase (joint_min_covariance_phase_tendsto τ θ)

private theorem actual_real_time_fdd (I : Finset ℝ≥0) :
    pathLaw.map (fun w : C(ℝ≥0, ℝ) => fun t : I => w t.val) =
      BrownianReal.projectiveFamily I := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hread : Measurable (fun w : C(ℝ≥0, ℝ) => fun t : I => w t.val) :=
    Measurable.of_eval (fun t => path_eval_measurable t.val)
  apply finite_fourier_extensionality
  intro θ
  have htest : Continuous (fun v : I → ℝ =>
      Complex.exp (((∑ i : I, θ i*v i) : ℝ)*Complex.I)) := by
    fun_prop
  rw [integral_map hread.aemeasurable htest.measurable.aestronglyMeasurable]
  calc
    _ = Complex.exp (-((∑ i : I, ∑ j : I,
        θ i*θ j*min (i.val : ℝ) (j.val : ℝ)) : ℂ)/2) :=
      actual_real_time_joint_fourier (fun i : I => i.val) θ
    _ = _ := (projective_read_fourier_explicit I (fun i : I => i) θ).symm

private theorem actual_path_isBrownianReal :
    IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) pathLaw where
  toIsPreBrownianReal := {
    hasLaw := fun I => {
      aemeasurable := (Measurable.of_eval (fun t : I => path_eval_measurable t.val)).aemeasurable
      map_eq := actual_real_time_fdd I
    }
  }
  cont := Filter.Eventually.of_forall (fun w => w.continuous)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
