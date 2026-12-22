module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Effective Stirling remainder needed by B and direct (6)-(7).

Mathlib supplies the Stirling-sequence limit and Robbins' stepwise bound.
Subtracting 1/(12n) makes the log sequence increasing, so its limit gives
the effective upper bound. The effective lower bound is supplied by the
same fixed Mathlib version. All estimates hold for every positive n.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace CurieWeiss

noncomputable section

def stirlingLogRemainder (n : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)

private def correctedStirling (k : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k + 1 : ℕ) : ℝ))

private theorem correctedStirling_monotone : Monotone correctedStirling := by
  apply monotone_nat_of_le_succ
  intro k
  have h := Stirling.log_stirlingSeq_sdiff_le (k + 1)
  have hfrac : 1 / (12 * ((k + 1 : ℕ) : ℝ)) - 1 / (12 * ((k + 2 : ℕ) : ℝ)) =
      1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
    push_cast
    field_simp (disch := positivity)
    ring
  dsimp [correctedStirling]
  have heq : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by congr 1
  rw [heq]
  linarith only [h, hfrac]

private theorem correctedStirling_limit :
    Tendsto correctedStirling atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
  have hs : Tendsto (fun k : ℕ => Stirling.stirlingSeq (k + 1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have hl := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp hs
  have hn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun k : ℕ => 12 * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    hn.const_mul_atTop (by norm_num)
  have hi : Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  change Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k + 1)) -
    1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (Real.log (Real.sqrt Real.pi)))
  simpa only [sub_zero, Function.comp_def] using hl.sub hi

theorem stirlingLogRemainder_bounds (n : ℕ) (hn : 0 < n) :
    0 ≤ stirlingLogRemainder n ∧ stirlingLogRemainder n ≤ 1 / (12 * (n : ℝ)) := by
  have hlow := Stirling.sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hn)
  have hlog : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) :=
    Real.log_le_log (by positivity) hlow
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hu := correctedStirling_monotone.ge_of_tendsto correctedStirling_limit k
  dsimp [correctedStirling] at hu
  dsimp [stirlingLogRemainder]
  exact ⟨sub_nonneg.mpr hlog, by linarith only [hu]⟩

theorem log_factorial_stirling_remainder (n : ℕ) (hn : 0 < n) :
    Real.log (n.factorial : ℝ) =
      ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
        Real.log (2 * Real.pi) / 2 + stirlingLogRemainder n := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold stirlingLogRemainder
  rw [Stirling.log_stirlingSeq_formula,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnr,
    Real.log_div hnr (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring

end

end CurieWeiss
