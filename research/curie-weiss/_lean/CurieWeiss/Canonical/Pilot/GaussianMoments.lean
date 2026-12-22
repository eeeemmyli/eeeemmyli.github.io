module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Set Filter MeasureTheory
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- Absolute polynomial moments of a positive Gaussian are integrable. -/
theorem gaussian_abs_moment_integrable (c : ℝ) (hc : 0 < c) (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * Real.exp (-c * x ^ 2)) := by
  have hm : (-1 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)
  have H := (integrable_rpow_mul_exp_neg_mul_sq hc hm).norm
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _)] using H

/-- Translation and dilation preserve Gaussian moments with the exact width factor. -/
theorem gaussian_abs_moment_scale (c : ℝ) (hc : 0 < c)
    (a w : ℝ) (hw : 0 < w) (m : ℕ) :
    Integrable
      (fun x : ℝ => |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2)) ∧
    (∫ x : ℝ, |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2)) =
      w ^ (m + 1) * (∫ x : ℝ, |x| ^ m * Real.exp (-c * x ^ 2)) := by
  let f : ℝ → ℝ := fun x => |x| ^ m * Real.exp (-c * x ^ 2)
  have hf : Integrable f := gaussian_abs_moment_integrable c hc m
  have hscale (x : ℝ) :
      |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2) =
        w ^ m * f ((x - a) / w) := by
    dsimp only [f]
    have he : -c * (x - a) ^ 2 / w ^ 2 = -c * ((x - a) / w) ^ 2 := by
      rw [div_pow]
      ring
    have hp : |x - a| ^ m = w ^ m * |(x - a) / w| ^ m := by
      rw [abs_div, abs_of_pos hw, div_pow]
      rw [mul_comm (w ^ m), div_mul_cancel₀ _ (pow_ne_zero m hw.ne')]
    rw [he, hp, mul_assoc]
  constructor
  · have H := ((hf.comp_div hw.ne').comp_sub_right a).const_mul (w ^ m)
    exact H.congr (Filter.Eventually.of_forall (fun x => (hscale x).symm))
  · simp_rw [hscale]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun y : ℝ => f (y / w)) a, Measure.integral_comp_div,
      abs_of_pos hw, smul_eq_mul, pow_succ]
    ring

/-- The constant depends only on the fixed Gaussian coefficient, uniformly over
all translations, positive widths, and integer moments through degree four. -/
theorem gaussian_moments_upto_four :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (a w : ℝ), 0 < w → ∀ m : ℕ, m ≤ 4 →
        Integrable
          (fun x : ℝ => |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2)) ∧
        (∫ x : ℝ, |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2)) ≤
          C * w ^ (m + 1) := by
  intro c hc
  let M : ℕ → ℝ := fun m => ∫ x : ℝ, |x| ^ m * Real.exp (-c * x ^ 2)
  have hM (m : ℕ) : 0 ≤ M m :=
    integral_nonneg (fun x => mul_nonneg (pow_nonneg (abs_nonneg x) m)
      (Real.exp_pos _).le)
  let C : ℝ := 1 + ∑ m ∈ Finset.range 5, M m
  have hsum : 0 ≤ ∑ m ∈ Finset.range 5, M m :=
    Finset.sum_nonneg (fun m _ => hM m)
  refine ⟨C, by dsimp only [C]; linarith only [hsum], ?_⟩
  intro a w hw m hm
  obtain ⟨hint, heq⟩ := gaussian_abs_moment_scale c hc a w hw m
  refine ⟨hint, ?_⟩
  have hmrange : m ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
  have hmC : M m ≤ C := by
    have H := Finset.single_le_sum (fun k _ => hM k) hmrange
    dsimp only [C]
    linarith only [H]
  rw [heq]
  calc
    _ = M m * w ^ (m + 1) := mul_comm _ _
    _ ≤ C * w ^ (m + 1) := mul_le_mul_of_nonneg_right hmC (pow_nonneg hw.le _)

/-- A degree-at-most-four polynomial can be absorbed into half the Gaussian
exponent. The coefficient depends only on the fixed positive decay rate. -/
theorem gaussian_moment_pointwise_envelope (c : ℝ) (hc : 0 < c)
    (t : ℝ) (m : ℕ) (hm : m ≤ 4) :
    |t| ^ m * Real.exp (-c * t ^ 2) ≤
      (1 + 8 / c ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
  have hu : 0 ≤ c / 2 * t ^ 2 := mul_nonneg (by positivity) (sq_nonneg t)
  have hquad := Real.quadratic_le_exp_of_nonneg hu
  have hquad' : (c / 2 * t ^ 2) ^ 2 / 2 ≤ Real.exp (c / 2 * t ^ 2) := by
    linarith only [hquad, hu]
  have hfour : |t| ^ 4 ≤ (8 / c ^ 2) * Real.exp (c / 2 * t ^ 2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    have habs : |t| ^ 4 = t ^ 4 := by
      calc
        _ = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = _ := by ring
    rw [habs]
    nlinarith only [hquad']
  have hpow : |t| ^ m ≤ 1 + |t| ^ 4 := by
    rcases le_total |t| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg t) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hm).trans (le_add_of_nonneg_left zero_le_one)
  have hexp : 1 ≤ Real.exp (c / 2 * t ^ 2) := Real.one_le_exp_iff.mpr hu
  have hpoly : |t| ^ m ≤ (1 + 8 / c ^ 2) * Real.exp (c / 2 * t ^ 2) := by
    calc
      _ ≤ 1 + |t| ^ 4 := hpow
      _ ≤ Real.exp (c / 2 * t ^ 2) + (8 / c ^ 2) * Real.exp (c / 2 * t ^ 2) :=
        add_le_add hexp hfour
      _ = _ := by ring
  calc
    _ ≤ ((1 + 8 / c ^ 2) * Real.exp (c / 2 * t ^ 2)) * Real.exp (-c * t ^ 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- A Gaussian at a cell center is bounded by a Gaussian with half the decay
rate at any point in that cell, uniformly for mesh no larger than the width. -/
theorem gaussian_cell_pointwise (c : ℝ) (hc : 0 < c)
    (a w h u y : ℝ) (hw : 0 < w) (_hh : 0 ≤ h) (hhw : h ≤ w)
    (hy : |y - u| ≤ h / 2) :
    Real.exp (-c * (u - a) ^ 2 / w ^ 2) ≤
      Real.exp (c / 4) * Real.exp (-(c / 2) * (y - a) ^ 2 / w ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hyw : |y - u| ≤ w / 2 := hy.trans (by linarith only [hhw])
  have hyw' : (y - u) ^ 2 ≤ w ^ 2 / 4 := by
    have H := (sq_le_sq₀ (abs_nonneg (y - u)) (by positivity : 0 ≤ w / 2)).mpr hyw
    rw [sq_abs] at H
    nlinarith only [H]
  have htri : (y - a) ^ 2 ≤ 2 * (u - a) ^ 2 + 2 * (y - u) ^ 2 := by
    nlinarith only [sq_nonneg ((u - a) - (y - u))]
  apply (div_le_iff₀ (sq_pos_of_pos hw)).mpr
  have hrew : (c / 4 + -(c / 2) * (y - a) ^ 2 / w ^ 2) * w ^ 2 =
      c * w ^ 2 / 4 - c / 2 * (y - a) ^ 2 := by
    field_simp [hw.ne']; ring
  rw [hrew]
  nlinarith only [mul_le_mul_of_nonneg_left htri hc.le,
    mul_le_mul_of_nonneg_left hyw' hc.le]

/-- A normalized Gaussian bound on every finite stretch of an arbitrarily
shifted lattice. Its constant is independent of shift, width, mesh, and length. -/
theorem gaussian_shifted_grid_sum (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a r h w : ℝ), 0 < h → 0 < w → h / w ≤ 1 →
      ∀ n : ℕ,
      h * (∑ k ∈ Finset.range n,
        Real.exp (-c * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2)) ≤ C * w := by
  obtain ⟨C0, hC0, hmoment⟩ := gaussian_moments_upto_four (c / 2) (by positivity)
  refine ⟨Real.exp (c / 4) * C0, mul_pos (Real.exp_pos _) hC0, ?_⟩
  intro a r h w hh hw hhw n
  have hhw' : h ≤ w := (div_le_one hw).mp hhw
  let X : ℕ → ℝ := fun k => r + h * (k : ℝ) - h / 2
  let f : ℝ → ℝ := fun y => Real.exp (-(c / 2) * (y - a) ^ 2 / w ^ 2)
  have hXstep (k : ℕ) : X (k + 1) - X k = h := by
    dsimp only [X]
    push_cast
    ring
  have hXmono : Monotone X := by
    intro i j hij
    dsimp only [X]
    have H := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hh.le
    linarith only [H]
  obtain ⟨hf, hbound⟩ := hmoment a w hw 0 (by norm_num)
  simp only [pow_zero, one_mul, Nat.zero_add, pow_one] at hf hbound
  change Integrable f at hf
  change (∫ y : ℝ, f y) ≤ C0 * w at hbound
  have hcell (k : ℕ) :
      h * Real.exp (-c * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2) ≤
        Real.exp (c / 4) * (∫ y in X k..X (k + 1), f y) := by
    have H :
        (∫ _y in X k..X (k + 1),
          Real.exp (-c * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2)) ≤
        ∫ y in X k..X (k + 1), Real.exp (c / 4) * f y := by
      apply intervalIntegral.integral_mono_on (hXmono (Nat.le_succ k))
        intervalIntegrable_const ((hf.const_mul (Real.exp (c / 4))).intervalIntegrable)
      intro y hy
      apply gaussian_cell_pointwise c hc a w h (r + h * (k : ℝ)) y hw hh.le hhw'
      apply abs_le.mpr
      dsimp only [X] at hy
      push_cast at hy
      constructor <;> linarith only [hy.1, hy.2]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, hXstep,
      intervalIntegral.integral_const_mul] using H
  calc
    _ = ∑ k ∈ Finset.range n,
        h * Real.exp (-c * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range n,
        Real.exp (c / 4) * (∫ y in X k..X (k + 1), f y) :=
      Finset.sum_le_sum (fun k _ => hcell k)
    _ = Real.exp (c / 4) * (∫ y in X 0..X n, f y) := by
      rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals]
      intro k hk
      exact hf.intervalIntegrable
    _ ≤ Real.exp (c / 4) * (∫ y : ℝ, f y) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le (hXmono (Nat.zero_le n))]
      exact setIntegral_le_integral hf (Filter.Eventually.of_forall (fun y => (Real.exp_pos _).le))
    _ ≤ Real.exp (c / 4) * (C0 * w) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := by ring

/-- The pointwise polynomial absorption includes the exact dimensional factor. -/
theorem gaussian_scaled_moment_envelope (c : ℝ) (hc : 0 < c)
    (a w x : ℝ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 4) :
    |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2) ≤
      ((1 + 8 / c ^ 2) * w ^ m) *
        Real.exp (-(c / 2) * (x - a) ^ 2 / w ^ 2) := by
  have H := mul_le_mul_of_nonneg_left
    (gaussian_moment_pointwise_envelope c hc ((x - a) / w) m hm)
    (pow_nonneg hw.le m)
  have hscale (d : ℝ) :
      |x - a| ^ m * Real.exp (-d * (x - a) ^ 2 / w ^ 2) =
        w ^ m * (|(x - a) / w| ^ m * Real.exp (-d * ((x - a) / w) ^ 2)) := by
    have he : -d * (x - a) ^ 2 / w ^ 2 = -d * ((x - a) / w) ^ 2 := by
      rw [div_pow]
      ring
    have hp : |x - a| ^ m = w ^ m * |(x - a) / w| ^ m := by
      rw [abs_div, abs_of_pos hw, div_pow]
      rw [mul_comm (w ^ m), div_mul_cancel₀ _ (pow_ne_zero m hw.ne')]
    rw [he, hp, mul_assoc]
  rw [hscale]
  have he : -(c / 2) * ((x - a) / w) ^ 2 = -(c / 2) * (x - a) ^ 2 / w ^ 2 := by
    rw [div_pow]
    ring
  simpa only [he, mul_assoc, mul_left_comm, mul_comm] using H

/-- Every absolute moment through order four obeys the normalized shifted-grid
bound, independently of how the Gaussian center meets the lattice. -/
theorem gaussian_shifted_grid_moments_upto_four (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a r h w : ℝ), 0 < h → 0 < w → h / w ≤ 1 →
      ∀ (n m : ℕ), m ≤ 4 →
      h * (∑ k ∈ Finset.range n,
        |r + h * (k : ℝ) - a| ^ m *
          Real.exp (-c * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2)) ≤
        C * w ^ (m + 1) := by
  obtain ⟨C0, hC0, hgrid⟩ := gaussian_shifted_grid_sum (c / 2) (by positivity)
  let B : ℝ := 1 + 8 / c ^ 2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B * C0, mul_pos hB hC0, ?_⟩
  intro a r h w hh hw hhw n m hm
  calc
    _ ≤ h * (∑ k ∈ Finset.range n, (B * w ^ m) *
        Real.exp (-(c / 2) * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      exact Finset.sum_le_sum (fun k _ =>
        gaussian_scaled_moment_envelope c hc a w (r + h * (k : ℝ)) hw m hm)
    _ = (B * w ^ m) * (h * (∑ k ∈ Finset.range n,
        Real.exp (-(c / 2) * (r + h * (k : ℝ) - a) ^ 2 / w ^ 2))) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (B * w ^ m) * (C0 * w) :=
      mul_le_mul_of_nonneg_left (hgrid a r h w hh hw hhw n)
        (mul_nonneg hB.le (pow_nonneg hw.le m))
    _ = _ := by rw [pow_succ]; ring

/-- Integration of the four actual powers in the centered-phase remainder.
The coefficients are arbitrary nonnegative numbers, so no model conclusion
or unfinished phase comparison is assumed by this analytic lemma. -/
theorem gaussian_four_term_integral (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a w : ℝ), 0 < w →
      ∀ (A B D E : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ D → 0 ≤ E →
      Integrable (fun x : ℝ =>
        (A * |x - a| ^ 4 + B * |x - a| ^ 3 + D * |x - a| ^ 2 + E * |x - a|) *
          Real.exp (-c * (x - a) ^ 2 / w ^ 2)) ∧
      (∫ x : ℝ,
        (A * |x - a| ^ 4 + B * |x - a| ^ 3 + D * |x - a| ^ 2 + E * |x - a|) *
          Real.exp (-c * (x - a) ^ 2 / w ^ 2)) ≤
        C * w * (A * w ^ 4 + B * w ^ 3 + D * w ^ 2 + E * w) := by
  obtain ⟨C, hC, hmom⟩ := gaussian_moments_upto_four c hc
  refine ⟨C, hC, ?_⟩
  intro a w hw A B D E hA hB hD hE
  let f : ℕ → ℝ → ℝ := fun m x => |x - a| ^ m * Real.exp (-c * (x - a) ^ 2 / w ^ 2)
  obtain ⟨hi4, hb4⟩ := hmom a w hw 4 (by norm_num)
  obtain ⟨hi3, hb3⟩ := hmom a w hw 3 (by norm_num)
  obtain ⟨hi2, hb2⟩ := hmom a w hw 2 (by norm_num)
  obtain ⟨hi1, hb1⟩ := hmom a w hw 1 (by norm_num)
  change Integrable (f 4) at hi4
  change Integrable (f 3) at hi3
  change Integrable (f 2) at hi2
  change Integrable (f 1) at hi1
  have hfun :
      (fun x : ℝ =>
        (A * |x - a| ^ 4 + B * |x - a| ^ 3 + D * |x - a| ^ 2 + E * |x - a|) *
          Real.exp (-c * (x - a) ^ 2 / w ^ 2)) =
      (fun x => A * f 4 x + B * f 3 x + D * f 2 x + E * f 1 x) := by
    funext x
    dsimp only [f]
    simp only [pow_one]
    ring
  rw [hfun]
  refine ⟨(((hi4.const_mul A).add (hi3.const_mul B)).add (hi2.const_mul D)).add
    (hi1.const_mul E), ?_⟩
  have hi4A : Integrable (fun x => A * f 4 x) := hi4.const_mul A
  have hi3B : Integrable (fun x => B * f 3 x) := hi3.const_mul B
  have hi2D : Integrable (fun x => D * f 2 x) := hi2.const_mul D
  have hi1E : Integrable (fun x => E * f 1 x) := hi1.const_mul E
  have hi43 : Integrable (fun x => A * f 4 x + B * f 3 x) := hi4A.add hi3B
  have hi432 : Integrable (fun x => A * f 4 x + B * f 3 x + D * f 2 x) := hi43.add hi2D
  rw [integral_add hi432 hi1E, integral_add hi43 hi2D, integral_add hi4A hi3B,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  calc
    _ ≤ A * (C * w ^ (4 + 1)) + B * (C * w ^ (3 + 1)) +
        D * (C * w ^ (2 + 1)) + E * (C * w ^ (1 + 1)) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hb4 hA) (mul_le_mul_of_nonneg_left hb3 hB))
        (mul_le_mul_of_nonneg_left hb2 hD)) (mul_le_mul_of_nonneg_left hb1 hE)
    _ = _ := by ring

/-- The four-term width cost in (14), before imposing any estimate on q. -/
theorem gaussian_four_term_width_cost (n d q : ℝ) (hn : 0 < n) (hd : 0 < d) :
    n * (d ^ 3 * (1 / Real.sqrt (n * d)) ^ 4 +
      q * d ^ 2 * Real.sqrt d * (1 / Real.sqrt (n * d)) ^ 3 +
      q ^ 2 * d ^ 2 * (1 / Real.sqrt (n * d)) ^ 2 +
      Real.sqrt d * (1 / Real.sqrt (n * d)) / n ^ 3) =
      d / n + q * d / Real.sqrt n + q ^ 2 * d +
        1 / (n ^ 2 * Real.sqrt n) := by
  rw [Real.sqrt_mul hn.le]
  have hsn := Real.sq_sqrt hn.le
  have hsd := Real.sq_sqrt hd.le
  have hsnpos := Real.sqrt_pos.mpr hn
  have hsdpos := Real.sqrt_pos.mpr hd
  generalize Real.sqrt n = u at *
  generalize Real.sqrt d = v at *
  rw [← hsn, ← hsd]
  field_simp [hsnpos.ne', hsdpos.ne']

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
