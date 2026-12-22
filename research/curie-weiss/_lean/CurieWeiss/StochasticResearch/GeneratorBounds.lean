module

import all CurieWeiss.HyperbolicAlgebra

/-!
Finite-N generator admissibility for subsequent stochastic construction.
These private results do not define a process or identify a hitting-time expectation.
-/
set_option autoImplicit false

namespace CurieWeiss.StochasticResearch
noncomputable section

private theorem upward_rate_bounds (N k : ℕ) (β : ℝ) (hk : k ≤ N) :
    0 ≤ upwardRate N k β ∧ upwardRate N k β ≤ (N : ℝ) - k := by
  have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have hf : 0 ≤ ((N : ℝ) - k) / 2 := div_nonneg (sub_nonneg.mpr hkR) (by norm_num)
  have h0 : 0 ≤ 1 + Real.tanh (β * edgeMidpoint N k) := by
    linarith [Real.neg_one_lt_tanh (β * edgeMidpoint N k)]
  have h2 : 1 + Real.tanh (β * edgeMidpoint N k) ≤ 2 := by
    linarith [Real.tanh_lt_one (β * edgeMidpoint N k)]
  unfold upwardRate
  refine ⟨mul_nonneg hf h0, ?_⟩
  calc
    _ ≤ ((N : ℝ) - k) / 2 * 2 := mul_le_mul_of_nonneg_left h2 hf
    _ = _ := by ring

private theorem downward_rate_bounds (N k : ℕ) (β : ℝ) :
    0 ≤ downwardRate N k β ∧ downwardRate N k β ≤ k := by
  have hf : 0 ≤ (k : ℝ) / 2 := div_nonneg (Nat.cast_nonneg k) (by norm_num)
  have h0 : 0 ≤ 1 - Real.tanh (β * (magnetization N k - 1 / (N : ℝ))) := by
    linarith [Real.tanh_lt_one (β * (magnetization N k - 1 / (N : ℝ)))]
  have h2 : 1 - Real.tanh (β * (magnetization N k - 1 / (N : ℝ))) ≤ 2 := by
    linarith [Real.neg_one_lt_tanh (β * (magnetization N k - 1 / (N : ℝ)))]
  unfold downwardRate
  refine ⟨mul_nonneg hf h0, ?_⟩
  calc
    _ ≤ (k : ℝ) / 2 * 2 := mul_le_mul_of_nonneg_left h2 hf
    _ = _ := by ring

private theorem clock_weights (N k : ℕ) (β : ℝ) (hN : 0 < N) (hk : k ≤ N) :
    0 ≤ upwardRate N k β / N ∧
    0 ≤ downwardRate N k β / N ∧
    0 ≤ 1 - (upwardRate N k β + downwardRate N k β) / N ∧
    upwardRate N k β / N + downwardRate N k β / N +
      (1 - (upwardRate N k β + downwardRate N k β) / N) = 1 := by
  have hu := upward_rate_bounds N k β hk
  have hd := downward_rate_bounds N k β
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have htotal : upwardRate N k β + downwardRate N k β ≤ (N : ℝ) := by
    linarith [hu.2, hd.2]
  have hfrac : (upwardRate N k β + downwardRate N k β) / N ≤ 1 :=
    (div_le_one hn).2 htotal
  refine ⟨div_nonneg hu.1 hn.le, div_nonneg hd.1 hn.le, ?_, ?_⟩
  · linarith
  · ring

private theorem noise_square_matches_variance (N : ℕ) (β m : ℝ)
    (hN : 0 < N) (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    (Real.sqrt (2 * exactAmplitude N β m / N)) ^ 2 =
      jumpInstantaneousVariance N β m := by
  have ha := exactAmplitude_pos N β m hN hm0 hm1
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hnonneg : 0 ≤ 2 * exactAmplitude N β m / N :=
    div_nonneg (mul_nonneg (by norm_num) ha.le) hn.le
  calc
    _ = 2 * exactAmplitude N β m / N := Real.sq_sqrt hnonneg
    _ = _ := (exact_variance_matching N β m).symm

end
end CurieWeiss.StochasticResearch
