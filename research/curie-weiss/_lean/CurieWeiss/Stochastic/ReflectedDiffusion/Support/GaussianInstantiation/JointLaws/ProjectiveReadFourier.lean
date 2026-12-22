module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.JointLaws.ProjectiveReadMoments
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Actual finite projective Gaussian linear reads. No assumed Gaussian-law premise.
Explicit min-covariance substitution waits for the read-moment predecessor admission. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.JointLaws
noncomputable section

private def projectiveReadLinearForm {ι : Type*} [Fintype ι] (S : Finset ℝ≥0)
    (r : ι → S) (a : ι → ℝ) : StrongDual ℝ (S → ℝ) := by
  classical
  exact ∑ i : ι, a i • ContinuousLinearMap.proj (R := ℝ) (r i)

private theorem projectiveReadLinearForm_apply {ι : Type*} [Fintype ι] (S : Finset ℝ≥0)
    (r : ι → S) (a : ι → ℝ) (z : S → ℝ) :
    projectiveReadLinearForm S r a z = ∑ i : ι, a i*z (r i) := by
  classical
  simp [projectiveReadLinearForm, ContinuousLinearMap.sum_apply]

private theorem projective_read_linear_gaussian_law {ι : Type*} [Fintype ι] (S : Finset ℝ≥0)
    (r : ι → S) (a : ι → ℝ) :
    (BrownianReal.projectiveFamily S).map (projectiveReadLinearForm S r a) =
      gaussianReal ((BrownianReal.projectiveFamily S)[projectiveReadLinearForm S r a])
        (Var[projectiveReadLinearForm S r a; BrownianReal.projectiveFamily S]).toNNReal :=
  IsGaussian.map_eq_gaussianReal (projectiveReadLinearForm S r a)

private theorem projective_read_fourier_moments {ι : Type*} [Fintype ι] (S : Finset ℝ≥0)
    (r : ι → S) (a : ι → ℝ) :
    (∫ z : S → ℝ, Complex.exp (((∑ i : ι, a i*z (r i)) : ℝ)*Complex.I)
      ∂BrownianReal.projectiveFamily S) =
      Complex.exp (((∫ z : S → ℝ, ∑ i : ι, a i*z (r i) ∂BrownianReal.projectiveFamily S) : ℝ)*Complex.I -
        (Var[fun z : S → ℝ => ∑ i : ι, a i*z (r i); BrownianReal.projectiveFamily S] : ℂ)/2) := by
  let L := projectiveReadLinearForm S r a
  have hG : HasGaussianLaw L (BrownianReal.projectiveFamily S) :=
    IsGaussian.hasGaussianLaw L.measurable.aemeasurable
  have h := hG.charFun_map_eq (1:ℝ)
  have hchar : charFun ((BrownianReal.projectiveFamily S).map L) (1:ℝ) =
      ∫ z : S → ℝ, Complex.exp ((L z : ℝ)*Complex.I) ∂BrownianReal.projectiveFamily S := by
    rw [charFun_apply_real, integral_map L.measurable.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_one, one_mul]
  rw [hchar] at h
  simpa [L, projectiveReadLinearForm_apply] using h

private theorem projective_read_fourier_explicit {ι : Type*} [Fintype ι] (S : Finset ℝ≥0)
    (r : ι → S) (a : ι → ℝ) :
    (∫ z : S → ℝ, Complex.exp (((∑ i : ι, a i*z (r i)) : ℝ)*Complex.I)
      ∂BrownianReal.projectiveFamily S) =
      Complex.exp (-((∑ i : ι, ∑ j : ι,
        a i*a j*min ((r i).val : ℝ) ((r j).val : ℝ)) : ℂ)/2) := by
  rw [projective_read_fourier_moments, projective_weighted_read_mean,
    projective_weighted_read_variance]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  push_cast
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.JointLaws
