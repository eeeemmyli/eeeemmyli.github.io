module

public import CurieWeiss.PhaseResidualBounds

/-!
Uniform finite-N bounds retained in direct (18).

Only a bounded finitePhaseIntegral is needed for an O(1/N) remainder;
no sharper delta-dependent bound is assumed. The denominator is bounded
below by 1/2 from the actual phase profile. This module does not assert
that the Green ratio equals the phase exponential.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

noncomputable section

theorem finiteQ_uniform_bounds (N : ℕ) (δ : ℝ) (hN : 0 < N)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    0 ≤ finiteQ N (1 + δ) ∧
      0 ≤ (N : ℝ) * finiteQ N (1 + δ) ∧
      (N : ℝ) * finiteQ N (1 + δ) ≤ 1 + δ ∧
      |(N : ℝ) * finiteQ N (1 + δ) - (1 + δ)| ≤ 1 / (N : ℝ) ^ 2 ∧
      (N : ℝ) * finiteQ N (1 + δ) ^ 2 ≤ 2 / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβ : 0 ≤ 1 + δ := by linarith
  have heta : 0 ≤ (1 + δ) / (N : ℝ) := div_nonneg hβ hn.le
  have hq0 : 0 ≤ finiteQ N (1 + δ) := tanh_nonneg_of_nonneg _ heta
  have hq : finiteQ N (1 + δ) ≤ (1 + δ) / (N : ℝ) := tanh_le_self _ heta
  have hqN : (N : ℝ) * finiteQ N (1 + δ) ≤ 1 + δ := by
    calc
      _ ≤ (N : ℝ) * ((1 + δ) / (N : ℝ)) := mul_le_mul_of_nonneg_left hq hn.le
      _ = _ := by field_simp [hn.ne']
  have hβ2 : (1 + δ) ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ hβ (by linarith : 1 + δ ≤ 4 / 3) 2
    norm_num at h
    linarith only [h]
  have hβ3 : (1 + δ) ^ 3 ≤ 3 := by
    have h := pow_le_pow_left₀ hβ (by linarith : 1 + δ ≤ 4 / 3) 3
    norm_num at h
    linarith only [h]
  have hg := (finiteQ_remainder N (1 + δ) hβ hN).2
  have hgap : |(N : ℝ) * finiteQ N (1 + δ) - (1 + δ)| ≤ 1 / (N : ℝ) ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hqN)]
    have heq : (N : ℝ) * ((1 + δ) / (N : ℝ) - finiteQ N (1 + δ)) =
        (1 + δ) - (N : ℝ) * finiteQ N (1 + δ) := by field_simp [hn.ne']
    calc
      _ = (N : ℝ) * ((1 + δ) / (N : ℝ) - finiteQ N (1 + δ)) := by rw [heq]; ring
      _ ≤ (N : ℝ) * ((1 + δ) ^ 3 / (3 * (N : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hg hn.le
      _ = ((1 + δ) ^ 3 / 3) / (N : ℝ) ^ 2 := by field_simp [hn.ne']
      _ ≤ 1 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith only [hβ3]) (sq_nonneg _)
  have hq2 : finiteQ N (1 + δ) ^ 2 ≤ ((1 + δ) / (N : ℝ)) ^ 2 := by nlinarith
  have hq2N : (N : ℝ) * finiteQ N (1 + δ) ^ 2 ≤ 2 / (N : ℝ) := by
    calc
      _ ≤ (N : ℝ) * ((1 + δ) / (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hq2 hn.le
      _ = (1 + δ) ^ 2 / (N : ℝ) := by field_simp [hn.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hβ2 hn.le
  exact ⟨hq0, mul_nonneg hn.le hq0, hqN, hgap, hq2N⟩

theorem finitePhase_density_bounded (N : ℕ) (δ s x : ℝ) (hN : 0 < N)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    |finitePhaseIntegrand N (1 + δ) x| ≤ 2 := by
  obtain ⟨hz0, hza⟩ := reducedSlope_profile_bound δ s x hδ hδ0 hs hroot hx
  have hq0 := (finiteQ_uniform_bounds N δ hN hδ hδ0).1
  have hq1 : finiteQ N (1 + δ) ≤ 1 := (Real.tanh_lt_one _).le
  have ht0 : 0 ≤ localTanh (1 + δ) x := tanh_nonneg_of_nonneg _ (mul_nonneg (by linarith) hx.1)
  have ht1 : localTanh (1 + δ) x ≤ 1 := (Real.tanh_lt_one _).le
  have hqt : finiteQ N (1 + δ) * localTanh (1 + δ) x ≤ 1 :=
    le_trans (mul_le_mul hq1 ht1 ht0 (by norm_num)) (by norm_num)
  have hzlow : -(δ * x) ≤ reducedSlope (1 + δ) x := by
    rw [abs_of_nonpos hz0] at hza
    linarith only [hza]
  have hp : reducedSlope (1 + δ) x ≤
      finiteQ N (1 + δ) * localTanh (1 + δ) x * reducedSlope (1 + δ) x := by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hqt hz0
  have hdx : δ * x ≤ 1 / 100 := by
    calc
      δ * x ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.2, hs.2]) hδ.le
      _ ≤ _ := by simpa only [mul_one] using hδ0
  have hden : 1 / 2 ≤ 1 + finiteQ N (1 + δ) * localTanh (1 + δ) x * reducedSlope (1 + δ) x := by
    linarith only [hp, hzlow, hdx]
  have hdenpos : 0 < 1 + finiteQ N (1 + δ) * localTanh (1 + δ) x * reducedSlope (1 + δ) x := by
    linarith only [hden]
  have hz2 : reducedSlope (1 + δ) x ^ 2 < 1 := by
    rw [reducedSlope_eq_tanh (1 + δ) x ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hs.2⟩]
    exact Real.tanh_sq_lt_one _
  have hzabs : |reducedSlope (1 + δ) x| ≤ 1 := le_trans hza (by linarith only [hdx])
  have ht2 : localTanh (1 + δ) x ^ 2 ≤ 1 := (Real.tanh_sq_lt_one _).le
  have hprod0 : 0 ≤ localTanh (1 + δ) x ^ 2 * |reducedSlope (1 + δ) x| :=
    mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hprod : localTanh (1 + δ) x ^ 2 * |reducedSlope (1 + δ) x| ≤ 1 :=
    le_trans (mul_le_mul ht2 hzabs (abs_nonneg _) (by norm_num)) (by norm_num)
  have hnum : localTanh (1 + δ) x ^ 2 * |reducedSlope (1 + δ) x| *
      (1 - reducedSlope (1 + δ) x ^ 2) ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (reducedSlope (1 + δ) x)] :
      1 - reducedSlope (1 + δ) x ^ 2 ≤ 1) hprod0
    nlinarith only [hle, hprod]
  unfold finitePhaseIntegrand
  have hzsqpos : 0 ≤ 1 - reducedSlope (1 + δ) x ^ 2 := sub_nonneg.mpr hz2.le
  rw [abs_div, abs_of_pos hdenpos, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg (localTanh (1 + δ) x)), abs_of_nonneg hzsqpos]
  apply (div_le_iff₀ hdenpos).2
  linarith only [hnum, hden]

theorem finitePhase_integral_bounded (N : ℕ) (δ s : ℝ) (hN : 0 < N)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) : |finitePhaseIntegral N (1 + δ) s| ≤ 2 := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], le_trans hx.2 hs.2.le⟩
  have ht := (continuous_localTanh (1 + δ)).continuousOn (s := Icc (0 : ℝ) s)
  have hz := (continuousOn_reducedSlope (1 + δ)).mono hsub
  have hc : ContinuousOn (finitePhaseIntegrand N (1 + δ)) (Icc (0 : ℝ) s) := by
    apply (((ht.pow 2).mul hz).mul (continuousOn_const.sub (hz.pow 2))).div
      (continuousOn_const.add ((continuousOn_const.mul ht).mul hz))
    intro x hx
    exact (reduced_denominator_pos N (1 + δ) x hN (hsub hx).1 (hsub hx).2).ne'
  have hI : IntervalIntegrable (fun x => |finitePhaseIntegrand N (1 + δ) x|) volume 0 s :=
    hc.abs.intervalIntegrable_of_Icc hs.1.le
  have hconst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 s := intervalIntegrable_const
  calc
    _ ≤ ∫ x in (0 : ℝ)..s, |finitePhaseIntegrand N (1 + δ) x| :=
      intervalIntegral.abs_integral_le_integral_abs hs.1.le
    _ ≤ ∫ _x in (0 : ℝ)..s, (2 : ℝ) := intervalIntegral.integral_mono_on hs.1.le hI hconst
      (fun x hx => finitePhase_density_bounded N δ s x hN hδ hδ0 hs hroot hx)
    _ = 2 * s := by simp; ring
    _ ≤ 2 := by linarith [hs.2]

end

end CurieWeiss
