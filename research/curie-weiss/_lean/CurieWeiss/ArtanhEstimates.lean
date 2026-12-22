module

public import CurieWeiss.PotentialCalculus

/-!
Parameter-uniform root and profile inputs for B/R and Q9-Q11 / direct (9),(20).

Intuition: artanh'(y)-1=y^2/(1-y^2). Bounding its denominator on [0,x]
gives the cubic bounds. Subtracting two further Taylor terms leaves the
positive derivative y^6/(1-y^2), uniformly bounded by 4*y^6/3 on [0,1/2].
Strategy: integrate derivative inequalities via the mean-value monotonicity
theorem, then cancel the positive root in artanh(s)=(1+delta)*s.

Every bound has an explicit constant. The root bounds apply to any root in
(0,1); existence and uniqueness are separate obligations, not assumptions
that the final main theorem is allowed to leave unproved.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace CurieWeiss

private theorem nonneg_of_derivative_on_segment
    (H D : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hz : H 0 = 0)
    (hd : ∀ y ∈ Icc 0 x, HasDerivAt H (D y) y)
    (hD : ∀ y ∈ Icc 0 x, 0 ≤ D y) : 0 ≤ H x := by
  have hc : ContinuousOn H (Icc 0 x) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hm : MonotoneOn H (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) x) hc
    · intro y hy
      exact (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y (interior_subset hy)).deriv]
      exact hD y (interior_subset hy)
  simpa only [hz] using hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx

theorem one_sub_sq_pos_of_mem (x : ℝ) (hx : x ∈ Ioo (-1) 1) : 0 < 1 - x ^ 2 := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  nlinarith only [mul_pos hp hm]

private theorem hasDerivAt_artanh_cubic_gap (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (fun y : ℝ => Real.artanh y - y - y ^ 3 / 3)
      (x ^ 4 / (1 - x ^ 2)) x := by
  have hd := ((hasDerivAt_artanh_exact x hx).sub (hasDerivAt_id x)).sub
    (((hasDerivAt_id x).pow 3).div_const 3)
  convert hd using 1
  · funext y
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    field_simp [(one_sub_sq_pos_of_mem x hx).ne']
    ring

theorem artanh_cubic_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 3 / 3 ≤ Real.artanh x - x := by
  have hg : 0 ≤ Real.artanh x - x - x ^ 3 / 3 := by
    apply nonneg_of_derivative_on_segment
      (fun y => Real.artanh y - y - y ^ 3 / 3)
      (fun y => y ^ 4 / (1 - y ^ 2)) x hx0 (by simp)
    · intro y hy
      exact hasDerivAt_artanh_cubic_gap y ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx1⟩
    · intro y hy
      exact div_nonneg (pow_nonneg hy.1 4)
        (one_sub_sq_pos_of_mem y ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx1⟩).le
  linarith only [hg]

theorem artanh_cubic_upper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.artanh x - x ≤ x ^ 3 / (3 * (1 - x ^ 2)) := by
  have hs : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem x ⟨by linarith, hx1⟩
  let H : ℝ → ℝ := fun y => y ^ 3 / (3 * (1 - x ^ 2)) - (Real.artanh y - y)
  let D : ℝ → ℝ := fun y => y ^ 2 / (1 - x ^ 2) - y ^ 2 / (1 - y ^ 2)
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt H (D y) y := by
    have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx1⟩
    have h := (((hasDerivAt_id y).pow 3).div_const (3 * (1 - x ^ 2))).sub
      ((hasDerivAt_artanh_exact y hy').sub (hasDerivAt_id y))
    convert h using 1
    · funext z
      simp only [H, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [D, id_eq]
      field_simp [hs.ne', (one_sub_sq_pos_of_mem y hy').ne']
      ring
  have hD (y : ℝ) (hy : y ∈ Icc 0 x) : 0 ≤ D y := by
    have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx1⟩
    have hyden := one_sub_sq_pos_of_mem y hy'
    have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (add_nonneg hx0 hy.1)]
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hyden hs).2
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hsq)]
  have h := nonneg_of_derivative_on_segment H D x hx0 (by simp [H]) hd hD
  dsimp [H] at h
  linarith only [h]

theorem artanh_fifth_order_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.artanh x - x - x ^ 3 / 3 - x ^ 5 / 5 ∧
      Real.artanh x - x - x ^ 3 / 3 - x ^ 5 / 5 ≤ (4 / 21 : ℝ) * x ^ 7 := by
  let R : ℝ → ℝ := fun y => Real.artanh y - y - y ^ 3 / 3 - y ^ 5 / 5
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) :
      HasDerivAt R (y ^ 6 / (1 - y ^ 2)) y := by
    have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h := (hasDerivAt_artanh_cubic_gap y hy').sub
      (((hasDerivAt_id y).pow 5).div_const 5)
    convert h using 1
    · funext z
      simp only [R, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      field_simp [(one_sub_sq_pos_of_mem y hy').ne']
      ring
  constructor
  · apply nonneg_of_derivative_on_segment R (fun y => y ^ 6 / (1 - y ^ 2)) x hx0 (by simp [R]) hd
    intro y hy
    exact div_nonneg (pow_nonneg hy.1 6)
      (one_sub_sq_pos_of_mem y ⟨by linarith [hy.1], by linarith [hy.2]⟩).le
  · let H : ℝ → ℝ := fun y => (4 / 21 : ℝ) * y ^ 7 - R y
    let D : ℝ → ℝ := fun y => (4 / 3 : ℝ) * y ^ 6 - y ^ 6 / (1 - y ^ 2)
    have hdH (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt H (D y) y := by
      convert (((hasDerivAt_id y).pow 7).const_mul (4 / 21 : ℝ)).sub (hd y hy) using 1
      · funext z
        simp only [H, Pi.sub_apply, Pi.pow_apply, id_eq]
      · simp only [D, id_eq]
        ring
    have hD (y : ℝ) (hy : y ∈ Icc 0 x) : 0 ≤ D y := by
      have hy2 : y ^ 2 ≤ 1 / 4 := by
        nlinarith [hy.1, hy.2, mul_nonneg (by linarith [hy.2] : 0 ≤ 1 / 2 - y)
          (by linarith [hy.1] : 0 ≤ 1 / 2 + y)]
      have hden := one_sub_sq_pos_of_mem y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hden).2
      nlinarith only [mul_nonneg (pow_nonneg hy.1 6) (sub_nonneg.mpr hy2)]
    have h := nonneg_of_derivative_on_segment H D x hx0 (by simp [H, R]) hdH hD
    dsimp [H, R] at h
    linarith only [h]

/-- Exact root bounds, conditional only on the root's defining equation. -/
theorem curieWeiss_root_bounds (δ s : ℝ) (hδ : 0 < δ) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) :
    3 * δ / (1 + 3 * δ) ≤ s ^ 2 ∧ s ^ 2 ≤ 3 * δ := by
  have hl := artanh_cubic_lower s hs.1.le hs.2
  have hu := artanh_cubic_upper s hs.1.le hs.2
  have hden : 0 < 1 - s ^ 2 := one_sub_sq_pos_of_mem s ⟨by linarith [hs.1], hs.2⟩
  have hlow : 3 * δ ≤ (1 + 3 * δ) * s ^ 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hden)).mp hu
    rw [hroot] at h
    have hmul : s * (3 * δ) ≤ s * ((1 + 3 * δ) * s ^ 2) := by nlinarith only [h]
    exact (mul_le_mul_iff_right₀ hs.1).mp hmul
  have hupp : s ^ 2 ≤ 3 * δ := by
    rw [hroot] at hl
    apply (mul_le_mul_iff_right₀ hs.1).mp
    nlinarith only [hl]
  exact ⟨(div_le_iff₀ (by linarith : 0 < 1 + 3 * δ)).2 (by nlinarith only [hlow]), hupp⟩

end CurieWeiss
