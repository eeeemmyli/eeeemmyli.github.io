module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.SecondJumpGeometry
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLawProbability
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLawMap
import CurieWeiss.Stochastic.CTMC.Frozen.MarksIndependent
import CurieWeiss.Stochastic.CTMC.Frozen.MarkLawProbability
import Mathlib.Probability.CDF

                                                                 
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped ENNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem sample_marks_law (p : Parameters) (start : State p) :
    (sampleLaw p start).map (fun ω : Sample p => ω.val.2) = markLaw := by
  calc
    _ = ((sampleLaw p start).map (Subtype.val : Sample p → RawSample p)).map Prod.snd := by
      symm
      exact Measure.map_map (μ := sampleLaw p start) measurable_snd measurable_subtype_coe
    _ = (drivingLaw p start).map Prod.snd := by rw [sampleLaw_map]
    _ = markLaw := by simp [drivingLaw]

private theorem sample_first_two_marks (p : Parameters) (start : State p) :
    (sampleLaw p start).map (fun ω : Sample p => (ω.val.2 0, ω.val.2 1)) =
      unitExponentialLaw.prod unitExponentialLaw := by
  calc
    _ = ((sampleLaw p start).map (fun ω : Sample p => ω.val.2)).map
        (fun e : ℕ → ℝ => (e 0,e 1)) := by
      symm
      exact Measure.map_map (by fun_prop) (measurable_snd.comp measurable_subtype_coe)
    _ = markLaw.map (fun e : ℕ → ℝ => (e 0,e 1)) := by rw [sample_marks_law]
    _ = _ := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => unitExponentialLaw) (by decide : (0:ℕ) ≠ 1)

private theorem exp_one_cdf_le_linear (x : ℝ) (hx : 0 ≤ x) :
    unitExponentialLaw (Iic x) ≤ ENNReal.ofReal x := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  change expMeasure 1 (Iic x) ≤ _
  rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num), if_pos hx]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.add_one_le_exp (-x)
  norm_num only [one_mul] at *
  linarith

private theorem second_jump_quadratic_bound (p : Parameters) (start : State p)
    (t : ℝ) (ht : 0 ≤ t) :
    sampleLaw p start {ω : Sample p | clockSum p ω.val 2 ≤ t} ≤
      ENNReal.ofReal ((p.N : ℝ)*t) * ENNReal.ofReal ((p.N : ℝ)*t) := by
  let x : ℝ := (p.N : ℝ)*t
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) ht
  have hsubset : {ω : Sample p | clockSum p ω.val 2 ≤ t} ⊆
      {ω : Sample p | ω.val.2 0 ≤ x ∧ ω.val.2 1 ≤ x} := by
    intro ω hω
    exact second_clock_small_marks p ω t hω
  have hpair := congrArg (fun μ : Measure (ℝ × ℝ) => μ ((Iic x) ×ˢ (Iic x)))
    (sample_first_two_marks p start)
  rw [Measure.map_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic),
    Measure.prod_prod] at hpair
  have heq : sampleLaw p start {ω : Sample p | ω.val.2 0 ≤ x ∧ ω.val.2 1 ≤ x} =
      unitExponentialLaw (Iic x) * unitExponentialLaw (Iic x) := by
    simpa only [Set.preimage, Set.mem_prod, Set.mem_Iic] using hpair
  exact (measure_mono hsubset).trans (heq.le.trans
    (mul_le_mul' (exp_one_cdf_le_linear x hx) (exp_one_cdf_le_linear x hx)))

end
end CurieWeiss.Stochastic.CTMC
