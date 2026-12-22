module

public import CurieWeiss.Conductance
public import CurieWeiss.Verification.EdgeIndex
public import Mathlib.Tactic.Linarith

public section

/-!
Exact edge reflection, equations R7-R8 of the inverse-conductance manuscript.
All identities use the original Model definitions. They hold for every real
beta and every actual edge k < N, so in particular on the manuscript's
even-N, near-critical domain. No asymptotic input is assumed.
-/

set_option autoImplicit false

namespace CurieWeiss

theorem edgeMidpoint_reflection (N k : ℕ) (hk : k < N) :
    edgeMidpoint N (N - 1 - k) = -edgeMidpoint N k := by
  have hN : 1 ≤ N := by omega
  have hk' : k ≤ N - 1 := by omega
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : N ≠ 0)
  unfold edgeMidpoint magnetization
  rw [Nat.cast_sub hk', Nat.cast_sub hN]
  norm_num only [Nat.cast_one]
  field_simp [hNr]
  ring

theorem binomial_edge_reflection (N k : ℕ) (hk : k < N) :
    (N - 1).choose (N - 1 - k) = (N - 1).choose k := by
  apply Nat.choose_symm
  omega

theorem choose_edge_factor (N k : ℕ) (hk : k < N) :
    ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) =
      (N : ℝ) * ((N - 1).choose k : ℝ) := by
  have hN : N - 1 + 1 = N := by omega
  have h := Nat.choose_mul_succ_eq (N - 1) k
  rw [hN] at h
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hk)] at hcast
  nlinarith [hcast]

theorem one_add_tanh_eq_exp_div_cosh (x : ℝ) :
    1 + Real.tanh x = Real.exp x / Real.cosh x := by
  have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (eq_div_iff hc).2
  calc
    (1 + Real.sinh x / Real.cosh x) * Real.cosh x =
        Real.cosh x + Real.sinh x := by field_simp
    _ = Real.exp x := Real.cosh_add_sinh x

/-- R7, including its exact finite-N exponential correction. -/
theorem midpoint_conductance_formula (N k : ℕ) (β : ℝ) (hk : k < N) :
    edgeConductance N k β =
      (N : ℝ) / 2 * ((N - 1).choose k : ℝ) *
        Real.exp (β * (N : ℝ) * edgeMidpoint N k ^ 2 / 2 + β / (2 * (N : ℝ))) /
        Real.cosh (β * edgeMidpoint N k) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : N ≠ 0)
  have hphase :
      β * (N : ℝ) * magnetization N k ^ 2 / 2 + β * edgeMidpoint N k =
        β * (N : ℝ) * edgeMidpoint N k ^ 2 / 2 + β / (2 * (N : ℝ)) := by
    unfold edgeMidpoint
    field_simp [hNr]
    ring
  unfold edgeConductance upwardRate stateWeight
  rw [one_add_tanh_eq_exp_div_cosh]
  calc
    (((N : ℝ) - (k : ℝ)) / 2 *
        (Real.exp (β * edgeMidpoint N k) / Real.cosh (β * edgeMidpoint N k))) *
        ((N.choose k : ℝ) * Real.exp (β * (N : ℝ) * magnetization N k ^ 2 / 2)) =
      (((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ)) / 2 *
        (Real.exp (β * (N : ℝ) * magnetization N k ^ 2 / 2) *
          Real.exp (β * edgeMidpoint N k)) / Real.cosh (β * edgeMidpoint N k) := by
      ring
    _ = (N : ℝ) / 2 * ((N - 1).choose k : ℝ) *
        Real.exp (β * (N : ℝ) * magnetization N k ^ 2 / 2 + β * edgeMidpoint N k) /
        Real.cosh (β * edgeMidpoint N k) := by
      rw [choose_edge_factor N k hk, Real.exp_add]
      ring
    _ = _ := by rw [hphase]

theorem edgeConductance_reflection (N k : ℕ) (β : ℝ) (hk : k < N) :
    edgeConductance N (N - 1 - k) β = edgeConductance N k β := by
  have hr : N - 1 - k < N := by omega
  rw [midpoint_conductance_formula N (N - 1 - k) β hr,
    midpoint_conductance_formula N k β hk,
    edgeMidpoint_reflection N k hk, binomial_edge_reflection N k hk]
  simp only [neg_sq, mul_neg, Real.cosh_neg]

theorem edgeResistance_reflection (N k : ℕ) (β : ℝ) (hk : k < N) :
    edgeResistance N (N - 1 - k) β = edgeResistance N k β := by
  unfold edgeResistance
  rw [edgeConductance_reflection N k β hk]

/-- All four assertions of the original equation R8. -/
theorem r8_reflection (N k : ℕ) (β : ℝ) (hk : k < N) :
    edgeMidpoint N (N - 1 - k) = -edgeMidpoint N k ∧
    (N - 1).choose (N - 1 - k) = (N - 1).choose k ∧
    edgeConductance N (N - 1 - k) β = edgeConductance N k β ∧
    edgeResistance N (N - 1 - k) β = edgeResistance N k β := by
  exact ⟨edgeMidpoint_reflection N k hk, binomial_edge_reflection N k hk,
    edgeConductance_reflection N k β hk, edgeResistance_reflection N k β hk⟩

end CurieWeiss
