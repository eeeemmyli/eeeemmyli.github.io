module

import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.ExponentialLaws
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.FirstJumpJointLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual one-jump approximation expectation; ordinary private candidate. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem one_jump_expectation (p : Parameters) (start : State p)
    (f : State p → ℝ) (B : ℝ) (hB : ∀ i, |f i| ≤ B) (t : ℝ≥0) :
    (∫ ω : Sample p, (if (t:ℝ) < clockSum p ω.val 1 then f start else f (ω.val.1 1))
      ∂sampleLaw p start) =
      f start * Real.exp (-(exitRate p start * (t:ℝ))) +
        (∫ j : State p, f j ∂embeddedKernel p start) *
          (1-Real.exp (-(exitRate p start * (t:ℝ)))) := by
  let a := exitRate p start
  let P := embeddedKernel p start
  let ν := expMeasure a
  let g : State p × ℝ → ℝ := fun z => if (t:ℝ) < z.2 then f start else f z.1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (exitRate_pos_le p start).1
  have hf : Measurable f := measurable_of_countable f
  have hP : Integrable f P := by
    exact Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ (fun j => by simpa only [Real.norm_eq_abs] using hB j))
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      measurable_const (hf.comp measurable_fst)
  have hgi : Integrable g (P.prod ν) := by
    apply Integrable.of_bound hg.aestronglyMeasurable B
    apply ae_of_all
    intro z
    dsimp [g]
    split_ifs <;> simpa only [Real.norm_eq_abs] using hB _
  have hm : Measurable (fun ω : Sample p => (ω.val.1 1, clockSum p ω.val 1)) :=
    (((measurable_pi_apply 1).comp measurable_fst).comp measurable_subtype_coe).prodMk
      ((renewal_measurable p 1).comp measurable_subtype_coe)
  have hmap : (∫ z, g z ∂(sampleLaw p start).map
      (fun ω : Sample p => (ω.val.1 1, clockSum p ω.val 1))) =
      ∫ ω : Sample p, (if (t:ℝ) < clockSum p ω.val 1 then f start else f (ω.val.1 1))
        ∂sampleLaw p start := integral_map hm.aemeasurable hg.aestronglyMeasurable
  have hinner (j : State p) : (∫ e : ℝ, g (j,e) ∂ν) =
      ν.real (Ioi (t:ℝ))*f start + ν.real (Iic (t:ℝ))*f j := by
    change (∫ e : ℝ, (Ioi (t:ℝ)).piecewise (fun _ => f start) (fun _ => f j) e ∂ν) = _
    rw [integral_piecewise measurableSet_Ioi
      (integrable_const _).integrableOn (integrable_const _).integrableOn]
    simp only [compl_Ioi, setIntegral_const, smul_eq_mul]
  have htail : ν.real (Ioi (t:ℝ)) = Real.exp (-(a*(t:ℝ))) := by
    rw [Measure.real, ProcessTheory.exp_tail a (t:ℝ) (exitRate_pos_le p start).1 t.property,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hc : ν.real (Iic (t:ℝ)) = 1-Real.exp (-(a*(t:ℝ))) := by
    change (expMeasure a).real (Iic (t:ℝ)) = _
    rw [← cdf_eq_real, cdf_expMeasure_eq (r := a) (exitRate_pos_le p start).1 (t:ℝ)]
    exact if_pos (show (0:ℝ) ≤ (t:ℝ) from t.property)
  rw [← hmap, first_jump_joint_law, integral_prod g hgi]
  simp_rw [hinner]
  rw [integral_add (integrable_const _) (hP.const_mul _), integral_const, integral_const_mul]
  have hPuniv : P.real Set.univ = 1 := by
    simp [P, Measure.real]
  simp only [hPuniv, one_smul, htail, hc]
  dsimp [a, P]
  ring

end
end CurieWeiss.Stochastic.CTMC
