module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.QuadraticVariation.DyadicLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Actual Brownian quadratic variation in probability, derived from admitted
centered-square moments. The elementary moment criterion is an infrastructure
lemma; its moment premise is discharged by the actual Gaussian producer. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actual_square_moment_inMeasure (F : ℕ → C(ℝ≥0,ℝ) → ℝ) (c : ℝ)
    (hI : ∀ n,Integrable (fun w => (F n w-c)^2) pathLaw)
    (hMom : Tendsto (fun n => ∫ w,(F n w-c)^2 ∂pathLaw) atTop (𝓝 0)) :
    TendstoInMeasure pathLaw F atTop (fun _ => c) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have hevent (n : ℕ) : {w : C(ℝ≥0,ℝ) | ε≤‖F n w-c‖}=
      {w : C(ℝ≥0,ℝ) | ε^2≤(F n w-c)^2} := by
    ext w
    change (ε≤|F n w-c|) ↔ ε^2≤(F n w-c)^2
    simpa only [sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg (F n w-c))).symm
  have hb (n : ℕ) : pathLaw.real {w : C(ℝ≥0,ℝ) | ε≤‖F n w-c‖}≤
      (∫ w,(F n w-c)^2 ∂pathLaw)/ε^2 := by
    rw [hevent,le_div_iff₀ (sq_pos_of_pos hε),mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (hI n) (ε^2)
  have ht : Tendsto (fun n => (∫ w,(F n w-c)^2 ∂pathLaw)/ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using hMom.div_const (ε^2)
  exact squeeze_zero (fun _ => measureReal_nonneg) hb ht

private def actualDyadicNoiseSquareSum (T : ℝ≥0) (n : ℕ) (W : C(ℝ≥0,ℝ)) : ℝ :=
  ∑ i : Fin (2^n), (W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val)^2

private theorem actualDyadicNoiseSquareSum_centered (T : ℝ≥0) (n : ℕ) (W : C(ℝ≥0,ℝ)) :
    actualDyadicNoiseSquareSum T n W-(T:ℝ)=actualDyadicQVSum T n (fun _ _ => (1:ℝ)) W := by
  have hwidth : (∑ _i : Fin (2^n), (dyadicStepWidth T n:ℝ))=(T:ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact_mod_cast actual_dyadic_clock_total T n
  simp only [actualDyadicQVSum,one_mul,Finset.sum_sub_distrib,hwidth,actualDyadicNoiseSquareSum]

private theorem actualDyadicNoiseSquareSum_tendstoInMeasure (T : ℝ≥0) :
    TendstoInMeasure pathLaw (actualDyadicNoiseSquareSum T) atTop (fun _ => (T:ℝ)) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hH : ∀ t : Icc (0:ℝ≥0) T, MemLp (fun _ : C(ℝ≥0,ℝ) => (1:ℝ)) 2 pathLaw :=
    fun _ => memLp_const 1
  have hI (n : ℕ) : Integrable (fun w : C(ℝ≥0,ℝ) =>
      (actualDyadicNoiseSquareSum T n w-(T:ℝ))^2) pathLaw := by
    have H := (actualDyadicQVSum_memLp_two T n (fun _ _ => (1:ℝ))
      (fun _ => measurable_const) hH).integrable_sq
    have he : (fun w : C(ℝ≥0,ℝ) => (actualDyadicNoiseSquareSum T n w-(T:ℝ))^2)=
        (fun w => (actualDyadicQVSum T n (fun _ _ => (1:ℝ)) w)^2) := by
      funext w
      rw [actualDyadicNoiseSquareSum_centered]
    rw [he]
    exact H
  have hm := actualDyadicQVSum_second_moment_tendsto_zero T (fun _ _ => (1:ℝ))
    (fun _ => measurable_const) hH 1 (by norm_num)
    (fun _ => ae_of_all _ fun _ => by norm_num)
  apply actual_square_moment_inMeasure (actualDyadicNoiseSquareSum T) (T:ℝ) hI
  have he : (fun n : ℕ => ∫ w : C(ℝ≥0,ℝ), (actualDyadicNoiseSquareSum T n w-(T:ℝ))^2 ∂pathLaw)=
      (fun n => ∫ w : C(ℝ≥0,ℝ), (actualDyadicQVSum T n (fun _ _ => (1:ℝ)) w)^2 ∂pathLaw) := by
    funext n
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      change (actualDyadicNoiseSquareSum T n w-(T:ℝ))^2=(actualDyadicQVSum T n (fun _ _ => (1:ℝ)) w)^2
      rw [actualDyadicNoiseSquareSum_centered]
  rw [he]
  exact hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
