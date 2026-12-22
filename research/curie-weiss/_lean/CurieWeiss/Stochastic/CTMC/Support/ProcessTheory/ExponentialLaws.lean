module

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

                                                                                 
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Real
namespace CurieWeiss.Stochastic.CTMC.ProcessTheory
noncomputable section
private lemma exp_tail (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r*t))) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hc : (expMeasure r).real (Iic t) = 1 - Real.exp (-(r*t)) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr, if_pos ht]
  have hs := probReal_add_probReal_compl (μ := expMeasure r) (s := Iic t) measurableSet_Iic
  have he : (expMeasure r).real (Ioi t) = Real.exp (-(r*t)) := by
    simp only [compl_Iic] at hs
    linarith
  calc
    expMeasure r (Ioi t) = ENNReal.ofReal ((expMeasure r).real (Ioi t)) := by
      symm
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = _ := congrArg ENNReal.ofReal he

private lemma exp1_tail (t : ℝ) (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  simpa using exp_tail 1 t (by norm_num) ht

-- Algebraic survival factorization, NOT a hypothesis of conditional independence.
private lemma exp1_tail_factor (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    expMeasure 1 (Ioi (s+t)) = expMeasure 1 (Ioi s) * expMeasure 1 (Ioi t) := by
  rw [exp1_tail (s+t) (add_nonneg hs ht), exp1_tail s hs, exp1_tail t ht,
    ← ENNReal.ofReal_mul (Real.exp_nonneg (-s)), ← Real.exp_add]
  congr 2
  ring

-- Scaling E/a gives rate a, not rate1/a. Full real measure equality is proved
-- on all Iic x, including x<0; no arbitrary default distribution or root.
private lemma exp1_div_map (a : ℝ) (ha : 0 < a) :
    (expMeasure 1).map (fun e : ℝ => e/a) = expMeasure a := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (μ := expMeasure 1) (f := fun e : ℝ => e/a)
    (by fun_prop) (s := Iic x) measurableSet_Iic]
  have he : (fun e : ℝ => e/a) ⁻¹' Iic x = Iic (a*x) := by
    ext e
    simp only [mem_preimage, mem_Iic]
    rw [div_le_iff₀ ha]
    rw [mul_comm x a]
  rw [he, ← ofReal_cdf, ← ofReal_cdf,
    cdf_expMeasure_eq (by norm_num), cdf_expMeasure_eq ha]
  by_cases hx : 0 ≤ x
  · simp only [if_pos hx, if_pos (mul_nonneg ha.le hx), one_mul]
  · have hax : ¬0 ≤ a*x := not_le.mpr (mul_neg_of_pos_of_neg ha (lt_of_not_ge hx))
    simp only [if_neg hx, if_neg hax]

end
end CurieWeiss.Stochastic.CTMC.ProcessTheory
