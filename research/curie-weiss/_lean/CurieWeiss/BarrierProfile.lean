module

public import CurieWeiss.RootGeometry
public import CurieWeiss.IntegratedPhase

/-!
Uniform signed profile estimates on the actual interval [0,s_delta].

These are the model-specific analytic inputs missing from the bare
3/40 polynomial integral. Root monotonicity proves the sign of r=-F';
the explicit artanh remainder compares r to delta*x-x^3/3. Factoring
the difference of cubes and using the verified tanh remainder then bounds
the actual limiting-barrier density by an integrable polynomial error.

All constants are explicit and independent of delta and N. No assumption
about the MFPT ratio, or about N*delta^5, appears.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace CurieWeiss

noncomputable section

def negativePhaseProfile (δ x : ℝ) : ℝ := -thermodynamicSlope (1 + δ) x

def physicalCubicProfile (δ x : ℝ) : ℝ := δ * x - x ^ 3 / 3

theorem thermodynamicSlope_nonpos_below_root (δ s x : ℝ) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    thermodynamicSlope (1 + δ) x ≤ 0 := by
  by_cases hz : x = 0
  · simp [hz, thermodynamicSlope]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hz)
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hxpos, lt_of_le_of_lt hx.2 hs.2⟩
    have h := artanh_ratio_strictMono.monotoneOn hx' hs hx.2
    change Real.artanh x / x ≤ Real.artanh s / s at h
    rw [hroot, mul_div_cancel_right₀ _ hs.1.ne'] at h
    have hm := (div_le_iff₀ hxpos).mp h
    unfold thermodynamicSlope
    linarith only [hm]

theorem profile_bounds (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    0 ≤ negativePhaseProfile δ x ∧
      negativePhaseProfile δ x ≤ physicalCubicProfile δ x ∧
      physicalCubicProfile δ x ≤ δ * x ∧
      physicalCubicProfile δ x - negativePhaseProfile δ x ≤ x ^ 5 := by
  have hb := (curieWeiss_root_bounds δ s hδ hs hroot).2
  have hsHalf : s ≤ 1 / 2 := by nlinarith [hs.1]
  have hxHalf : x ≤ 1 / 2 := le_trans hx.2 hsHalf
  have hx1 : x < 1 := by linarith
  have hl := artanh_cubic_lower x hx.1 hx1
  have h5 := artanh_fifth_order_bounds x hx.1 hxHalf
  have hpow : x ^ 7 ≤ x ^ 5 / 4 := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - x) (by linarith [hx.1] : 0 ≤ 1 / 2 + x)]
    calc
      x ^ 7 = x ^ 5 * x ^ 2 := by ring
      _ ≤ x ^ 5 * (1 / 4) := mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx.1 5)
      _ = x ^ 5 / 4 := by ring
  have hn := thermodynamicSlope_nonpos_below_root δ s x hs hroot hx
  dsimp [negativePhaseProfile, physicalCubicProfile, thermodynamicSlope] at *
  refine ⟨by linarith only [hn], by linarith only [hl], ?_, ?_⟩
  · nlinarith only [pow_nonneg hx.1 3]
  · nlinarith only [h5.2, hpow, pow_nonneg hx.1 5]

theorem profile_cube_error (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    0 ≤ physicalCubicProfile δ x ^ 3 - negativePhaseProfile δ x ^ 3 ∧
      physicalCubicProfile δ x ^ 3 - negativePhaseProfile δ x ^ 3 ≤ 3 * δ ^ 2 * x ^ 7 := by
  obtain ⟨hr, hrp, hpA, hgap⟩ := profile_bounds δ s x hδ hδ0 hs hroot hx
  have hp : 0 ≤ physicalCubicProfile δ x := le_trans hr hrp
  have hrA : negativePhaseProfile δ x ≤ δ * x := le_trans hrp hpA
  have hA : 0 ≤ δ * x := mul_nonneg hδ.le hx.1
  have hp2 : physicalCubicProfile δ x ^ 2 ≤ (δ * x) ^ 2 := by nlinarith
  have hr2 : negativePhaseProfile δ x ^ 2 ≤ (δ * x) ^ 2 := by nlinarith
  have hpr : physicalCubicProfile δ x * negativePhaseProfile δ x ≤ (δ * x) ^ 2 := by
    calc
      _ ≤ (δ * x) * negativePhaseProfile δ x := mul_le_mul_of_nonneg_right hpA hr
      _ ≤ (δ * x) * (δ * x) := mul_le_mul_of_nonneg_left hrA hA
      _ = _ := by ring
  have hfac : physicalCubicProfile δ x ^ 2 +
      physicalCubicProfile δ x * negativePhaseProfile δ x + negativePhaseProfile δ x ^ 2 ≤
        3 * (δ * x) ^ 2 := by linarith only [hp2, hr2, hpr]
  have hfac0 : 0 ≤ physicalCubicProfile δ x ^ 2 +
      physicalCubicProfile δ x * negativePhaseProfile δ x + negativePhaseProfile δ x ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hp hr)) (sq_nonneg _)
  have heq : physicalCubicProfile δ x ^ 3 - negativePhaseProfile δ x ^ 3 =
      (physicalCubicProfile δ x - negativePhaseProfile δ x) *
        (physicalCubicProfile δ x ^ 2 + physicalCubicProfile δ x * negativePhaseProfile δ x +
          negativePhaseProfile δ x ^ 2) := by ring
  rw [heq]
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hrp) hfac0
  · calc
      _ ≤ x ^ 5 * (physicalCubicProfile δ x ^ 2 +
          physicalCubicProfile δ x * negativePhaseProfile δ x + negativePhaseProfile δ x ^ 2) :=
        mul_le_mul_of_nonneg_right hgap hfac0
      _ ≤ x ^ 5 * (3 * (δ * x) ^ 2) := mul_le_mul_of_nonneg_left hfac (pow_nonneg hx.1 5)
      _ = _ := by ring

theorem limiting_barrier_density_error (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    0 ≤ physicalCubicProfile δ x ^ 3 / 3 - limitingBarrierIntegrand (1 + δ) x ∧
      physicalCubicProfile δ x ^ 3 / 3 - limitingBarrierIntegrand (1 + δ) x ≤
        δ ^ 2 * x ^ 7 + (2 / 15 : ℝ) * δ ^ 5 * x ^ 5 := by
  obtain ⟨hr, hrp, hpA, _⟩ := profile_bounds δ s x hδ hδ0 hs hroot hx
  obtain ⟨hc0, hc1⟩ := profile_cube_error δ s x hδ hδ0 hs hroot hx
  obtain ⟨ht0, ht1⟩ := tanh_cubic_remainder_bounds (negativePhaseProfile δ x) hr
  have hrA : negativePhaseProfile δ x ≤ δ * x := le_trans hrp hpA
  have hpow : negativePhaseProfile δ x ^ 5 ≤ δ ^ 5 * x ^ 5 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hr hrA 5
  change 0 ≤ physicalCubicProfile δ x ^ 3 / 3 -
      (negativePhaseProfile δ x - Real.tanh (negativePhaseProfile δ x)) ∧ _
  constructor
  · linarith only [hc0, ht0]
  · change physicalCubicProfile δ x ^ 3 / 3 -
        (negativePhaseProfile δ x - Real.tanh (negativePhaseProfile δ x)) ≤ _
    nlinarith only [hc1, ht1, hpow]

end

end CurieWeiss
