module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.FourthMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Data.Nat.Pairing

/-!
Private actual increment tails and duplicate-time consistency for the literal
countable Gaussian law. The concrete paired dyadic enumeration is not required
to be increasing or injective. No continuous extension is claimed here.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem actual_pair_increment_tail (t : ℕ → ℝ≥0) (i j : ℕ) (r : ℝ) (hr : 0 < r) :
    gaussianSequenceLaw t {x | r < ‖x i - x j‖} ≤
      ENNReal.ofReal (standardFourthConstant * (nndist (t i) (t j) : ℝ) ^ 2) /
        ENNReal.ofReal (r ^ (4 : ℕ)) := by
  have hf : Measurable (fun x : ℕ → ℝ => ENNReal.ofReal (‖x i - x j‖ ^ (4 : ℕ))) := by fun_prop
  have hε : ENNReal.ofReal (r ^ (4 : ℕ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr 4)).ne'
  calc
    _ ≤ gaussianSequenceLaw t {x : ℕ → ℝ |
        ENNReal.ofReal (r ^ (4 : ℕ)) ≤ ENNReal.ofReal (‖x i - x j‖ ^ (4 : ℕ))} := by
      apply measure_mono
      intro x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hx.le 4)
    _ ≤ (∫⁻ x : ℕ → ℝ, ENNReal.ofReal (‖x i - x j‖ ^ (4 : ℕ)) ∂gaussianSequenceLaw t) /
        ENNReal.ofReal (r ^ (4 : ℕ)) :=
      meas_ge_le_lintegral_div hf.aemeasurable hε ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (actual_increment_fourth_integrable t i j)
        (ae_of_all _ fun x => pow_nonneg (norm_nonneg (x i - x j)) 4),
        actual_increment_fourth_moment]

private theorem actual_pair_increment_tail_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ → ℝ≥0) (i j : ℕ) (r : ℝ), 0 < r →
      gaussianSequenceLaw t {x | r < ‖x i - x j‖} ≤
        ENNReal.ofReal (C * (nndist (t i) (t j) : ℝ) ^ 2) / ENNReal.ofReal (r ^ (4 : ℕ)) := by
  refine ⟨standardFourthConstant + 1, by linarith [standardFourthConstant_nonneg], ?_⟩
  intro t i j r hr
  apply (actual_pair_increment_tail t i j r hr).trans
  apply ENNReal.div_le_div_right
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (by linarith : standardFourthConstant ≤ standardFourthConstant + 1)
    (sq_nonneg _)

private theorem duplicate_time_coordinates_ae (t : ℕ → ℝ≥0) (i j : ℕ) (hij : t i = t j) :
    ∀ᵐ x ∂gaussianSequenceLaw t, x i = x j := by
  have hm : (gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i - x j) = Measure.dirac 0 := by
    rw [actual_gaussian_increment_law, hij, nndist_self, gaussianReal_zero_var]
  have hzero : ∀ᵐ z ∂(gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i - x j), z = 0 := by
    rw [hm]
    simp
  have hx := ae_of_ae_map
    (((measurable_pi_apply i).sub (measurable_pi_apply j)).aemeasurable) hzero
  filter_upwards [hx] with x h
  exact sub_eq_zero.mp h

private theorem duplicate_times_simultaneously_ae (t : ℕ → ℝ≥0) :
    ∀ᵐ x ∂gaussianSequenceLaw t, ∀ i j : ℕ, t i = t j → x i = x j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : t i = t j
  · filter_upwards [duplicate_time_coordinates_ae t i j hij] with x hx
    exact fun _ => hx
  · exact ae_of_all _ fun x h => False.elim (hij h)

private def dyadicTime (k : ℕ) : ℝ≥0 :=
  ((Nat.unpair k).2 : ℝ≥0) / (2 : ℝ≥0) ^ (Nat.unpair k).1

private theorem dyadicTime_pair (n k : ℕ) :
    dyadicTime (Nat.pair n k) = (k : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  simp only [dyadicTime, Nat.unpair_pair]

private theorem actual_dyadic_duplicate_consistency :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∀ i j : ℕ,
      dyadicTime i = dyadicTime j → x i = x j :=
  duplicate_times_simultaneously_ae dyadicTime

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
