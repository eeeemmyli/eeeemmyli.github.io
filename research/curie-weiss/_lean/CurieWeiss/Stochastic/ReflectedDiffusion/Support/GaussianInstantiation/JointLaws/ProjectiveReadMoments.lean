module

import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Moments.Covariance

/-! Actual finite Brownian Gaussian projective read moments; no assumed path-law Gaussianity.
All reads may repeat, include time0, and have singular covariance. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.JointLaws
noncomputable section

private theorem projective_read_mean {ι : Type*} [Fintype ι] (S : Finset ℝ≥0) (r : ι → S) (i : ι) :
    (∫ v : ι → ℝ, v i ∂(BrownianReal.projectiveFamily S).map (fun z : S → ℝ => fun j : ι => z (r j))) = 0 := by
  rw [integral_map (show AEMeasurable (fun z : S → ℝ => fun j : ι => z (r j))
    (BrownianReal.projectiveFamily S) from (Measurable.of_eval (fun j => measurable_pi_apply (r j))).aemeasurable)
    (show AEStronglyMeasurable (fun v : ι → ℝ => v i) _ from (measurable_pi_apply i).aestronglyMeasurable)]
  exact BrownianReal.integral_eval_projectiveFamily S (r i)

private theorem projective_read_covariance {ι : Type*} [Fintype ι] (S : Finset ℝ≥0) (r : ι → S) (i j : ι) :
    cov[fun v : ι → ℝ => v i, fun v : ι → ℝ => v j;
      (BrownianReal.projectiveFamily S).map (fun z : S → ℝ => fun k : ι => z (r k))] =
      min ((r i).val : ℝ) ((r j).val : ℝ) := by
  rw [covariance_map_fun (show AEStronglyMeasurable (fun v : ι → ℝ => v i) _ from
    (measurable_pi_apply i).aestronglyMeasurable)
    (show AEStronglyMeasurable (fun v : ι → ℝ => v j) _ from (measurable_pi_apply j).aestronglyMeasurable)
    (show AEMeasurable (fun z : S → ℝ => fun k : ι => z (r k)) (BrownianReal.projectiveFamily S) from
      (Measurable.of_eval (fun k => measurable_pi_apply (r k))).aemeasurable)]
  exact BrownianReal.covariance_eval_projectiveFamily S (r i) (r j)

private theorem projective_weighted_read_memLp_two {ι : Type*} [Fintype ι]
    (S : Finset ℝ≥0) (r : ι → S) (a : ι → ℝ) :
    MemLp (fun z : S → ℝ => ∑ i : ι, a i*z (r i)) 2 (BrownianReal.projectiveFamily S) := by
  classical
  have hi (i : ι) : MemLp (fun z : S → ℝ => a i*z (r i)) 2 (BrownianReal.projectiveFamily S) := by
    exact (IsGaussian.memLp_dual (BrownianReal.projectiveFamily S)
      (ContinuousLinearMap.proj (R := ℝ) (r i)) 2 (by norm_num)).const_mul (a i)
  simpa only using memLp_finsetSum Finset.univ (fun i _ => hi i)

private theorem projective_weighted_read_mean {ι : Type*} [Fintype ι]
    (S : Finset ℝ≥0) (r : ι → S) (a : ι → ℝ) :
    (∫ z : S → ℝ, ∑ i : ι, a i*z (r i) ∂BrownianReal.projectiveFamily S) = 0 := by
  classical
  have hi (i : ι) : Integrable (fun z : S → ℝ => a i*z (r i)) (BrownianReal.projectiveFamily S) := by
    exact (IsGaussian.integrable_dual (BrownianReal.projectiveFamily S)
      (ContinuousLinearMap.proj (R := ℝ) (r i))).const_mul (a i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul, BrownianReal.integral_eval_projectiveFamily, mul_zero, Finset.sum_const_zero]

private theorem projective_weighted_read_variance {ι : Type*} [Fintype ι]
    (S : Finset ℝ≥0) (r : ι → S) (a : ι → ℝ) :
    Var[fun z : S → ℝ => ∑ i : ι, a i*z (r i); BrownianReal.projectiveFamily S] =
      ∑ i : ι, ∑ j : ι, a i*a j*min ((r i).val : ℝ) ((r j).val : ℝ) := by
  classical
  have hi (i : ι) : MemLp (fun z : S → ℝ => a i*z (r i)) 2 (BrownianReal.projectiveFamily S) := by
    exact (IsGaussian.memLp_dual (BrownianReal.projectiveFamily S)
      (ContinuousLinearMap.proj (R := ℝ) (r i)) 2 (by norm_num)).const_mul (a i)
  have hs := projective_weighted_read_memLp_two S r a
  rw [← covariance_self hs.aemeasurable, covariance_fun_sum_left hi hs]
  apply Finset.sum_congr rfl
  intro i hix
  rw [covariance_fun_sum_right hi (hi i)]
  apply Finset.sum_congr rfl
  intro j hjx
  rw [covariance_const_mul_left, covariance_const_mul_right, BrownianReal.covariance_eval_projectiveFamily]
  simp only [NNReal.coe_min]
  ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.JointLaws
