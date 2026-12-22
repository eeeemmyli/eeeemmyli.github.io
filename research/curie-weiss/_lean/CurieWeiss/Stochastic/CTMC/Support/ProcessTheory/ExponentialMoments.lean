module

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

                                                                                 
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace CurieWeiss.Stochastic.CTMC.ProcessTheory
noncomputable section
private lemma exp_first_moment_density_integrable :
    Integrable ((Ioi (0:ℝ)).indicator (fun x : ℝ => Real.exp (-x)*x)) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have h := Real.GammaIntegral_convergent (s := (2:ℝ)) (by norm_num)
  simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one] using h

-- Literal equality at x=0 too: both density*x and indicated function vanish.
private lemma exp_first_moment_density_eq :
    (fun x : ℝ => (gammaPDF 1 1 x).toReal • x) =
      (Ioi (0:ℝ)).indicator (fun x : ℝ => Real.exp (-x)*x) := by
  funext x
  by_cases hx : 0 < x
  · simp [gammaPDF, gammaPDFReal, hx.le, Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),
      Real.Gamma_one, Real.exp_nonneg, smul_eq_mul]
  · have hle : x ≤ 0 := le_of_not_gt hx
    rcases hle.eq_or_lt with hzero | hneg
    · subst x
      simp [gammaPDF, gammaPDFReal]
    · simp [gammaPDF, gammaPDFReal, not_le.mpr hneg, hx, smul_eq_mul]

private lemma exp_one_integrable : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  have hm : Measurable (gammaPDF 1 1) :=
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have hfinite : ∀ᵐ x ∂volume, gammaPDF 1 1 x < ∞ := by
    exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)
  change Integrable (fun x : ℝ => x) (volume.withDensity (gammaPDF 1 1))
  apply (integrable_withDensity_iff_integrable_smul' hm hfinite).mpr
  rw [exp_first_moment_density_eq]
  exact exp_first_moment_density_integrable

private lemma exp_one_mean : ∫ x : ℝ, x ∂expMeasure 1 = 1 := by
  have hm : Measurable (gammaPDF 1 1) :=
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have hfinite : ∀ᵐ x ∂volume, gammaPDF 1 1 x < ∞ :=
    ae_of_all _ (fun x => ENNReal.ofReal_lt_top)
  change (∫ x : ℝ, x ∂volume.withDensity (gammaPDF 1 1)) = 1
  rw [integral_withDensity_eq_integral_toReal_smul hm hfinite,
    exp_first_moment_density_eq, integral_indicator measurableSet_Ioi]
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (2:ℝ)) (r := (1:ℝ)) (by norm_num) (by norm_num)
  have htwo : Real.Gamma (2:ℝ) = 1 := by
    have h := Real.Gamma_add_one (s := (1:ℝ)) (by norm_num)
    norm_num [Real.Gamma_one] at h ⊢
  simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, one_mul,
    one_div_one, Real.one_rpow, htwo, mul_one, mul_comm] using hg

end
end CurieWeiss.Stochastic.CTMC.ProcessTheory
