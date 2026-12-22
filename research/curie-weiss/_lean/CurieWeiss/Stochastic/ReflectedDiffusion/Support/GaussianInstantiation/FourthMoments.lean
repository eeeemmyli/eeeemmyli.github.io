module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.CoordinateLaws
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Private actual Gaussian fourth-moment scaling. The universal constant is the
finite fourth norm moment of the genuine standard Gaussian; its exact value
is not asserted. Scaling includes zero variance and the countable law is the
literal finite-Gaussian construction, not an assumed Brownian process.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem standard_fourth_integrable :
    Integrable (fun x : ℝ => ‖x‖ ^ (4 : ℕ)) (gaussianReal 0 1) := by
  have h : MemLp (fun x : ℝ => x) (4 : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (4 : ℝ≥0∞) (by norm_num)
  exact h.integrable_norm_pow (show (4 : ℕ) ≠ 0 by decide)

private def standardFourthConstant : ℝ :=
  ∫ x : ℝ, ‖x‖ ^ (4 : ℕ) ∂gaussianReal 0 1

private theorem standardFourthConstant_nonneg : 0 ≤ standardFourthConstant := by
  exact integral_nonneg fun x => pow_nonneg (norm_nonneg x) 4

private theorem standardFourthConstant_is_actual_finite_moment :
    (∫⁻ x : ℝ, ENNReal.ofReal (‖x‖ ^ (4 : ℕ)) ∂gaussianReal 0 1) < ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal standard_fourth_integrable
    (ae_of_all _ fun x => pow_nonneg (norm_nonneg x) 4)]
  exact ENNReal.ofReal_lt_top

private theorem gaussian_sqrt_scale (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z) = gaussianReal 0 v := by
  have hv : (⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (v : ℝ))
  simp only [mul_zero, mul_one] at h
  change (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z) =
    gaussianReal 0 (⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) at h
  exact h.trans (congrArg (fun w : ℝ≥0 => gaussianReal 0 w) hv)

private theorem sqrt_scaled_norm_fourth (v : ℝ≥0) (z : ℝ) :
    ‖Real.sqrt (v : ℝ) * z‖ ^ (4 : ℕ) = (v : ℝ) ^ 2 * ‖z‖ ^ (4 : ℕ) := by
  have hn : ‖Real.sqrt (v : ℝ)‖ = Real.sqrt (v : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : (Real.sqrt (v : ℝ)) ^ (4 : ℕ) = (v : ℝ) ^ 2 := by
    calc
      _ = ((Real.sqrt (v : ℝ)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt v.coe_nonneg]
  rw [norm_mul, mul_pow, hn, hp]

private theorem gaussian_fourth_moment_scaling (v : ℝ≥0) :
    (∫ x : ℝ, ‖x‖ ^ (4 : ℕ) ∂gaussianReal 0 v) = standardFourthConstant * (v : ℝ) ^ 2 := by
  have hs : AEMeasurable (fun z : ℝ => Real.sqrt (v : ℝ) * z) (gaussianReal 0 1) := by fun_prop
  have hf : AEStronglyMeasurable (fun x : ℝ => ‖x‖ ^ (4 : ℕ))
      ((gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z)) :=
    (show Measurable (fun x : ℝ => ‖x‖ ^ (4 : ℕ)) from by fun_prop).aestronglyMeasurable
  calc
    _ = ∫ x : ℝ, ‖x‖ ^ (4 : ℕ)
        ∂(gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v : ℝ) * z) := by rw [gaussian_sqrt_scale]
    _ = ∫ z : ℝ, ‖Real.sqrt (v : ℝ) * z‖ ^ (4 : ℕ) ∂gaussianReal 0 1 := integral_map hs hf
    _ = ∫ z : ℝ, (v : ℝ) ^ 2 * ‖z‖ ^ (4 : ℕ) ∂gaussianReal 0 1 :=
      integral_congr_ae (ae_of_all _ fun z => sqrt_scaled_norm_fourth v z)
    _ = (v : ℝ) ^ 2 * standardFourthConstant := integral_const_mul _ _
    _ = _ := mul_comm _ _

private theorem actual_increment_fourth_integrable (t : ℕ → ℝ≥0) (i j : ℕ) :
    Integrable (fun x : ℕ → ℝ => ‖x i - x j‖ ^ (4 : ℕ)) (gaussianSequenceLaw t) := by
  exact (actual_increment_memLp_four t i j).integrable_norm_pow (show (4 : ℕ) ≠ 0 by decide)

private theorem actual_increment_fourth_moment (t : ℕ → ℝ≥0) (i j : ℕ) :
    (∫ x : ℕ → ℝ, ‖x i - x j‖ ^ (4 : ℕ) ∂gaussianSequenceLaw t) =
      standardFourthConstant * (nndist (t i) (t j) : ℝ) ^ 2 := by
  have hm : AEMeasurable (fun x : ℕ → ℝ => x i - x j) (gaussianSequenceLaw t) :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)).aemeasurable
  have hf : AEStronglyMeasurable (fun z : ℝ => ‖z‖ ^ (4 : ℕ))
      ((gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i - x j)) :=
    (show Measurable (fun z : ℝ => ‖z‖ ^ (4 : ℕ)) from by fun_prop).aestronglyMeasurable
  calc
    _ = ∫ z : ℝ, ‖z‖ ^ (4 : ℕ)
        ∂(gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i - x j) := (integral_map hm hf).symm
    _ = ∫ z : ℝ, ‖z‖ ^ (4 : ℕ) ∂gaussianReal 0 (nndist (t i) (t j)) := by
      rw [actual_gaussian_increment_law]
    _ = _ := gaussian_fourth_moment_scaling _

private theorem actual_increment_fourth_moment_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ → ℝ≥0) (i j : ℕ),
      (∫ x : ℕ → ℝ, ‖x i - x j‖ ^ (4 : ℕ) ∂gaussianSequenceLaw t) ≤
        C * (nndist (t i) (t j) : ℝ) ^ 2 := by
  refine ⟨standardFourthConstant + 1, by linarith [standardFourthConstant_nonneg], ?_⟩
  intro t i j
  rw [actual_increment_fourth_moment]
  exact mul_le_mul_of_nonneg_right (by linarith : standardFourthConstant ≤ standardFourthConstant + 1)
    (sq_nonneg _)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
