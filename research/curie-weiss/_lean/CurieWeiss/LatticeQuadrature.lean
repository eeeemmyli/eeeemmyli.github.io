module

public import CurieWeiss.MidpointQuadrature
public import CurieWeiss.Model
public import Mathlib.Algebra.BigOperators.Intervals
public import Lean.Elab.Tactic.Omega

/-!
Midpoint quadrature on the actual Curie-Weiss one-sided edge interval.

The cells [m_k,m_(k+1)] concatenate exactly, their centers are the original
edgeMidpoint, and for even N the last endpoint m_(N/2) is zero. No endpoint
cell, half-cell or lattice factor is removed. The derivative assumptions
still need verification and uniform L1 estimates for the actual profiles.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Finset

namespace CurieWeiss

theorem midpoint_grid_error_L1
    (g dg ddg : ℝ → ℝ) (x : ℕ → ℝ) (i b : ℕ) (h : ℝ)
    (hib : i ≤ b) (hx : Monotone x)
    (hstep : ∀ k ∈ Finset.Ico i b, x (k + 1) - x k = h)
    (hg : ∀ y ∈ Icc (x i) (x b), HasDerivAt g (dg y) y)
    (hdg : ∀ y ∈ Icc (x i) (x b), HasDerivAt dg (ddg y) y)
    (hddg : ContinuousOn ddg (Icc (x i) (x b))) :
    |(∫ y in x i..x b, g y) - h * (∑ k ∈ Ico i b, g ((x k + x (k + 1)) / 2))| ≤
      (h ^ 2 / 8) * (∫ y in x i..x b, |ddg y|) := by
  have hsub (k : ℕ) (hk : k ∈ Finset.Ico i b) : Icc (x k) (x (k + 1)) ⊆ Icc (x i) (x b) := by
    have hk' := Finset.mem_Ico.mp hk
    exact Icc_subset_Icc (hx hk'.1) (hx (by omega))
  have hG : ContinuousOn g (Icc (x i) (x b)) :=
    fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have hGS : (∑ k ∈ Ico i b, ∫ y in x k..x (k + 1), g y) = ∫ y in x i..x b, g y :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hib
      (fun k hk => (hG.mono (hsub k (Finset.mem_Ico.mpr hk))).intervalIntegrable_of_Icc (hx (by omega)))
  have hDS : (∑ k ∈ Ico i b, ∫ y in x k..x (k + 1), |ddg y|) = ∫ y in x i..x b, |ddg y| :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hib
      (fun k hk => (hddg.abs.mono (hsub k (Finset.mem_Ico.mpr hk))).intervalIntegrable_of_Icc (hx (by omega)))
  have hcell (k : ℕ) (hk : k ∈ Finset.Ico i b) :
      |(∫ y in x k..x (k + 1), g y) - h * g ((x k + x (k + 1)) / 2)| ≤
        (h ^ 2 / 8) * (∫ y in x k..x (k + 1), |ddg y|) := by
    simpa only [hstep k hk] using midpoint_error_L1 g dg ddg (x k) (x (k + 1)) (hx (by omega))
      (fun y hy => hg y (hsub k hk hy)) (fun y hy => hdg y (hsub k hk hy)) (hddg.mono (hsub k hk))
  calc
    _ = |∑ k ∈ Ico i b,
        ((∫ y in x k..x (k + 1), g y) - h * g ((x k + x (k + 1)) / 2))| := by
      rw [sum_sub_distrib, ← mul_sum, hGS]
    _ ≤ ∑ k ∈ Ico i b,
        |(∫ y in x k..x (k + 1), g y) - h * g ((x k + x (k + 1)) / 2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico i b, (h ^ 2 / 8) * (∫ y in x k..x (k + 1), |ddg y|) :=
      sum_le_sum hcell
    _ = _ := by rw [← mul_sum, hDS]

theorem magnetization_monotone (N : ℕ) (hN : 0 < N) : Monotone (magnetization N) := by
  intro i j hij
  unfold magnetization
  have hn : 0 ≤ (N : ℝ) := (Nat.cast_pos.mpr hN).le
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num : (0 : ℝ) ≤ 2)) hn) 1

theorem magnetization_step (N k : ℕ) :
    magnetization N (k + 1) - magnetization N k = 2 / (N : ℝ) := by
  unfold magnetization
  push_cast
  ring

theorem edgeMidpoint_cell_center (N k : ℕ) :
    edgeMidpoint N k = (magnetization N k + magnetization N (k + 1)) / 2 := by
  unfold edgeMidpoint
  have h := magnetization_step N k
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem magnetization_half_even (N : ℕ) (hN : 0 < N) (hEven : Even N) :
    magnetization N (N / 2) = 0 := by
  have hmod : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hEven.two_dvd
  have hdiv : N / 2 + N / 2 = N := by omega
  have hreal : (N / 2 : ℕ) + (N / 2 : ℕ) = N := hdiv
  have hcast : ((N / 2 : ℕ) : ℝ) + ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hreal
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold magnetization
  field_simp [hn]
  nlinarith only [hcast]

theorem curieWeiss_midpoint_error_L1
    (g dg ddg : ℝ → ℝ) (N i : ℕ) (hN : 0 < N) (hEven : Even N) (hi : i ≤ N / 2)
    (hg : ∀ y ∈ Icc (magnetization N i) 0, HasDerivAt g (dg y) y)
    (hdg : ∀ y ∈ Icc (magnetization N i) 0, HasDerivAt dg (ddg y) y)
    (hddg : ContinuousOn ddg (Icc (magnetization N i) 0)) :
    |(∫ y in magnetization N i..(0 : ℝ), g y) -
        (2 / (N : ℝ)) * (∑ k ∈ Ico i (N / 2), g (edgeMidpoint N k))| ≤
      (1 / (2 * (N : ℝ) ^ 2)) * (∫ y in magnetization N i..(0 : ℝ), |ddg y|) := by
  have hb := magnetization_half_even N hN hEven
  have hG : ∀ y ∈ Icc (magnetization N i) (magnetization N (N / 2)), HasDerivAt g (dg y) y := by
    simpa only [hb] using hg
  have hDG : ∀ y ∈ Icc (magnetization N i) (magnetization N (N / 2)), HasDerivAt dg (ddg y) y := by
    simpa only [hb] using hdg
  have hDDG : ContinuousOn ddg (Icc (magnetization N i) (magnetization N (N / 2))) := by
    simpa only [hb] using hddg
  have H := midpoint_grid_error_L1 g dg ddg (magnetization N) i (N / 2) (2 / (N : ℝ)) hi
    (magnetization_monotone N hN) (fun k _ => magnetization_step N k) hG hDG hDDG
  have hconst : (2 / (N : ℝ)) ^ 2 / 8 = 1 / (2 * (N : ℝ) ^ 2) := by ring
  simpa only [hb, ← edgeMidpoint_cell_center, hconst] using H

end CurieWeiss
