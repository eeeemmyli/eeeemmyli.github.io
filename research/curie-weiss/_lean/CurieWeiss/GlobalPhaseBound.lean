module

public import CurieWeiss.RootGeometry
public import CurieWeiss.PhaseSymmetry
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
Global entropy-phase domination, B global phase bound / direct (9).

Instead of assuming a power-series convexity bound, prove that
artanh(x)/x-x^2/3 is increasing on (0,1) from the checked cubic artanh
bound. Hence F(x)-(x^2-s^2)^2/12 decreases up to s and increases after s.
Continuity extends the resulting inequality to the physical endpoint.
This is a standard derivative-comparison adaptation, not a new method.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace CurieWeiss

theorem artanh_ratio_cubic_monotone :
    MonotoneOn (fun x : ℝ => Real.artanh x / x - x ^ 2 / 3) (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt (fun y : ℝ => Real.artanh y / y - y ^ 2 / 3)
        ((x / (1 - x ^ 2) - Real.artanh x) / x ^ 2 - 2 * x / 3) x := by
    convert ((hasDerivAt_artanh_exact x ⟨by linarith [hx.1], hx.2⟩).div
      (hasDerivAt_id x) hx.1.ne').sub (((hasDerivAt_id x).pow 2).div_const 3) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.pow_apply, Pi.div_apply, id_eq]
    · simp only [id_eq]
      ring
  have hn (x : ℝ) (hx : x ∈ Ioo 0 1) :
      0 ≤ (x / (1 - x ^ 2) - Real.artanh x) / x ^ 2 - 2 * x / 3 := by
    have hden := one_sub_sq_pos_of_mem x ⟨by linarith [hx.1], hx.2⟩
    have hu := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hden)).mp
      (artanh_cubic_upper x hx.1.le hx.2)
    have hcross : (Real.artanh x + (2 * x / 3) * x ^ 2) * (1 - x ^ 2) ≤ x := by
      nlinarith only [hu, pow_nonneg hx.1.le 5]
    have hdiv := (le_div_iff₀ hden).2 hcross
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hx.1)).2
    linarith only [hdiv]
  apply monotoneOn_of_deriv_nonneg (convex_Ioo (0 : ℝ) 1)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hn x (interior_subset hx)

theorem continuous_entropyPotential (β : ℝ) : Continuous (entropyPotential β) := by
  unfold entropyPotential
  exact (((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2).sub
      ((continuous_const.mul (continuous_id.pow 2)).div_const 2)

theorem entropy_phase_quartic_interior (δ s x : ℝ) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (x ^ 2 - s ^ 2) ^ 2 / 12 ≤ entropyPotential (1 + δ) x - entropyPotential (1 + δ) s := by
  let H : ℝ → ℝ := fun y => entropyPotential (1 + δ) y - (y ^ 2 - s ^ 2) ^ 2 / 12
  have hd (y : ℝ) (hy : y ∈ Ioo (-1) 1) : HasDerivAt H
      (thermodynamicSlope (1 + δ) y - y * (y ^ 2 - s ^ 2) / 3) y := by
    convert (hasDerivAt_entropyPotential (1 + δ) y hy).sub
      (((((hasDerivAt_id y).pow 2).sub_const (s ^ 2)).pow 2).div_const 12) using 1
    · funext z
      simp only [H, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [Pi.pow_apply, id_eq]
      ring
  have hrootq : Real.artanh s / s = 1 + δ := by rw [hroot, mul_div_cancel_right₀ _ hs.1.ne']
  have hcancel (y : ℝ) (hy : 0 < y) :
      y * (Real.artanh y / y - y ^ 2 / 3) = Real.artanh y - y ^ 3 / 3 := by
    rw [mul_sub, mul_div_cancel₀ _ hy.ne']
    ring
  have hlo (y : ℝ) (hy : y ∈ Icc 0 s) :
      thermodynamicSlope (1 + δ) y - y * (y ^ 2 - s ^ 2) / 3 ≤ 0 := by
    by_cases hy0 : y = 0
    · simp [hy0, thermodynamicSlope]
    · have hyp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have h := artanh_ratio_cubic_monotone ⟨hyp, lt_of_le_of_lt hy.2 hs.2⟩ hs hy.2
      change Real.artanh y / y - y ^ 2 / 3 ≤ Real.artanh s / s - s ^ 2 / 3 at h
      rw [hrootq] at h
      have hm := mul_le_mul_of_nonneg_left h hyp.le
      rw [hcancel y hyp] at hm
      unfold thermodynamicSlope
      nlinarith only [hm]
  have hhi (y : ℝ) (hy0 : s ≤ y) (hy1 : y < 1) :
      0 ≤ thermodynamicSlope (1 + δ) y - y * (y ^ 2 - s ^ 2) / 3 := by
    have hyp : 0 < y := lt_of_lt_of_le hs.1 hy0
    have h := artanh_ratio_cubic_monotone hs ⟨hyp, hy1⟩ hy0
    change Real.artanh s / s - s ^ 2 / 3 ≤ Real.artanh y / y - y ^ 2 / 3 at h
    rw [hrootq] at h
    have hm := mul_le_mul_of_nonneg_left h hyp.le
    rw [hcancel y hyp] at hm
    unfold thermodynamicSlope
    nlinarith only [hm]
  have hc : Continuous H := by
    exact (continuous_entropyPotential (1 + δ)).sub
      (((continuous_id.pow 2).sub continuous_const).pow 2 |>.div_const 12)
  have hmin : H s ≤ H x := by
    by_cases hxs : x ≤ s
    · have hm : AntitoneOn H (Icc 0 s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) s) hc.continuousOn
        · intro y hy
          have hy' := interior_subset hy
          exact (hd y ⟨by linarith [hy'.1], lt_of_le_of_lt hy'.2 hs.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' := interior_subset hy
          rw [(hd y ⟨by linarith [hy'.1], lt_of_le_of_lt hy'.2 hs.2⟩).deriv]
          exact hlo y hy'
      exact hm ⟨hx0, hxs⟩ ⟨hs.1.le, le_rfl⟩ hxs
    · have hsx : s ≤ x := le_of_not_ge hxs
      have hm : MonotoneOn H (Icc s x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s x) hc.continuousOn
        · intro y hy
          have hy' := interior_subset hy
          exact (hd y ⟨by linarith [hy'.1, hs.1], lt_of_le_of_lt hy'.2 hx1⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' := interior_subset hy
          rw [(hd y ⟨by linarith [hy'.1, hs.1], lt_of_le_of_lt hy'.2 hx1⟩).deriv]
          exact hhi y hy'.1 (lt_of_le_of_lt hy'.2 hx1)
      exact hm ⟨le_rfl, hsx⟩ ⟨hsx, le_rfl⟩ hsx
  dsimp [H] at hmin
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at hmin
  linarith only [hmin]

theorem entropy_phase_quartic_bound (δ s x : ℝ) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 1) :
    (x ^ 2 - s ^ 2) ^ 2 / 12 ≤ entropyPotential (1 + δ) x - entropyPotential (1 + δ) s := by
  have hcl : closure (Ico (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ico (by norm_num)
  apply le_on_closure
    (s := Ico (0 : ℝ) 1)
    (fun y hy => entropy_phase_quartic_interior δ s y hs hroot hy.1 hy.2)
    (by fun_prop) ((continuous_entropyPotential (1 + δ)).sub continuous_const).continuousOn
  simpa only [hcl] using hx

end CurieWeiss
