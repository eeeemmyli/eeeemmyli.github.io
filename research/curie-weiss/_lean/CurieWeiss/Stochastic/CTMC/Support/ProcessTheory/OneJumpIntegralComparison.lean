module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.OneJumpPathComparison
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.SecondJumpProbability
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtMeasurable

                                                                                      
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem one_jump_integral_remainder (p : Parameters) (start : State p)
    (f : State p → ℝ) (B : ℝ) (hB : ∀ i, |f i| ≤ B) (t : ℝ≥0) :
    |(∫ ω : Sample p, f (stateAt p ω t) ∂sampleLaw p start) -
      ∫ ω : Sample p, (if (t:ℝ) < clockSum p ω.val 1 then f start else f (ω.val.1 1)) ∂sampleLaw p start| ≤
      2*B * (sampleLaw p start).real {ω : Sample p | clockSum p ω.val 2 ≤ (t:ℝ)} := by
  have hf : Measurable f := measurable_of_countable f
  have hstate : Integrable (fun ω : Sample p => f (stateAt p ω t)) (sampleLaw p start) := by
    apply Integrable.of_bound ((hf.comp (stateAt_measurable p t)).aestronglyMeasurable) B
    exact ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hB (stateAt p ω t))
  have hfirst : MeasurableSet {ω : Sample p | (t:ℝ) < clockSum p ω.val 1} :=
    measurableSet_lt measurable_const ((renewal_measurable p 1).comp measurable_subtype_coe)
  have happrox : Integrable
      (fun ω : Sample p => if (t:ℝ) < clockSum p ω.val 1 then f start else f (ω.val.1 1))
      (sampleLaw p start) := by
    apply Integrable.of_bound
      (Measurable.ite hfirst measurable_const
        (hf.comp ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_subtype_coe)))).aestronglyMeasurable B
    apply ae_of_all
    intro ω
    split_ifs <;> simpa only [Real.norm_eq_abs, Function.comp_apply] using hB _
  have hsecond : MeasurableSet {ω : Sample p | clockSum p ω.val 2 ≤ (t:ℝ)} :=
    measurableSet_le ((renewal_measurable p 2).comp measurable_subtype_coe) measurable_const
  have hcost : Integrable
      (fun ω : Sample p => if clockSum p ω.val 2 ≤ (t:ℝ) then 2*B else 0)
      (sampleLaw p start) := by
    exact (integrable_const (2*B)).indicator hsecond
  have hbound := integral_mono_ae (hstate.sub happrox).abs hcost
    (one_jump_test_error p start f B hB t)
  have heq : (∫ ω : Sample p, (if clockSum p ω.val 2 ≤ (t:ℝ) then 2*B else 0)
      ∂sampleLaw p start) =
      2*B * (sampleLaw p start).real {ω : Sample p | clockSum p ω.val 2 ≤ (t:ℝ)} := by
    rw [show (fun ω : Sample p => if clockSum p ω.val 2 ≤ (t:ℝ) then 2*B else 0) =
      {ω : Sample p | clockSum p ω.val 2 ≤ (t:ℝ)}.indicator (fun _ => 2*B) from rfl]
    rw [integral_indicator_const _ hsecond, smul_eq_mul, mul_comm]
  rw [← integral_sub hstate happrox]
  exact abs_integral_le_integral_abs.trans (hbound.trans_eq heq)

end
end CurieWeiss.Stochastic.CTMC
