module

public import CurieWeiss.GlobalPhaseBound

/-!
Explicit negative-well phase domination for direct (9).

The quartic bound covers the closed physical interval, including -1.
It yields a Gaussian envelope with coefficient delta/6, and a fixed
entropy gap of 1/300 on [-1,-1/2]. Summed/integrated normalized tails
and the analogous diffusion-phase estimates remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace CurieWeiss

theorem root_sq_ge_two_delta (δ s : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) : 2 * δ ≤ s ^ 2 := by
  have h := (curieWeiss_root_bounds δ s hδ hs hroot).1
  have hsmall := mul_le_mul_of_nonneg_left hδ0 hδ.le
  have hcomp : 2 * δ ≤ 3 * δ / (1 + 3 * δ) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 + 3 * δ)).2
    nlinarith only [hsmall, hδ]
  exact le_trans hcomp h

theorem entropy_phase_quartic_negative (δ s x : ℝ) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc (-1) 0) :
    (x ^ 2 - s ^ 2) ^ 2 / 12 ≤ entropyPotential (1 + δ) x - entropyPotential (1 + δ) (-s) := by
  have h := entropy_phase_quartic_bound δ s (-x) hs hroot ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa only [neg_sq, entropyPotential_even] using h

theorem entropy_phase_gaussian_positive (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 1) :
    (δ / 6) * (x - s) ^ 2 ≤ entropyPotential (1 + δ) x - entropyPotential (1 + δ) s := by
  have hq := entropy_phase_quartic_bound δ s x hs hroot hx
  have hb : s ^ 2 ≤ (x + s) ^ 2 := by
    nlinarith only [sq_nonneg x, mul_nonneg hx.1 hs.1.le]
  have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg (x - s))
  have h2 := mul_le_mul_of_nonneg_right (root_sq_ge_two_delta δ s hδ hδ0 hs hroot) (sq_nonneg (x - s))
  nlinarith only [hq, h1, h2]

theorem entropy_phase_gaussian_negative (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc (-1) 0) :
    (δ / 6) * (x + s) ^ 2 ≤ entropyPotential (1 + δ) x - entropyPotential (1 + δ) (-s) := by
  have h := entropy_phase_gaussian_positive δ s (-x) hδ hδ0 hs hroot
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hp : (-x - s) ^ 2 = (x + s) ^ 2 := by ring
  simpa only [hp, entropyPotential_even] using h

theorem negative_well_exponential_envelope (N : ℕ) (δ s x : ℝ)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc (-1) 0) :
    Real.exp (-(N : ℝ) * (entropyPotential (1 + δ) x - entropyPotential (1 + δ) (-s))) ≤
      Real.exp (-((N : ℝ) * δ / 6) * (x + s) ^ 2) := by
  have h := mul_le_mul_of_nonneg_left
    (entropy_phase_gaussian_negative δ s x hδ hδ0 hs hroot hx) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  apply Real.exp_le_exp.mpr
  nlinarith only [h]

theorem negative_endpoint_entropy_gap (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc (-1) (-1 / 2)) :
    (1 / 300 : ℝ) ≤ entropyPotential (1 + δ) x - entropyPotential (1 + δ) (-s) := by
  have hq := entropy_phase_quartic_negative δ s x hs hroot ⟨hx.1, by linarith [hx.2]⟩
  have hs2 := (curieWeiss_root_bounds δ s hδ hs hroot).2
  have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith [hx.2] : 1 / 2 ≤ -x) 2
    norm_num only [one_div_pow, neg_sq] at hpow
    nlinarith only [hpow]
  have hgap : (1 / 5 : ℝ) ≤ x ^ 2 - s ^ 2 := by nlinarith only [hx2, hs2, hδ0]
  have hsquare := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5) hgap 2
  nlinarith only [hq, hsquare]

end CurieWeiss
