module

public import CurieWeiss.Dynamics
public import CurieWeiss.TanhEstimates
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
Exact hyperbolic algebra for D9, Q1/Q6 and direct equation (5).
These identities are derived from sinh/cosh addition and the existing rates.
No potential comparison, root bound or asymptotic remainder is an assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace CurieWeiss

theorem tanh_add_denominator_pos (a b : ℝ) :
    0 < 1 + Real.tanh a * Real.tanh b := by
  have ha : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  have hb : Real.cosh b ≠ 0 := ne_of_gt (Real.cosh_pos b)
  have hm : (1 + Real.tanh a * Real.tanh b) * (Real.cosh a * Real.cosh b) =
      Real.cosh (a + b) := by
    rw [Real.tanh_eq_sinh_div_cosh a, Real.tanh_eq_sinh_div_cosh b, Real.cosh_add]
    field_simp [ha, hb]
  have hp : 0 < (1 + Real.tanh a * Real.tanh b) * (Real.cosh a * Real.cosh b) := by
    rw [hm]
    exact Real.cosh_pos (a + b)
  exact (mul_pos_iff_of_pos_right (mul_pos (Real.cosh_pos a) (Real.cosh_pos b))).mp hp

theorem tanh_add_exact (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) /
      (1 + Real.tanh a * Real.tanh b) := by
  have ha : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  have hb : Real.cosh b ≠ 0 := ne_of_gt (Real.cosh_pos b)
  have hnum : Real.sinh (a + b) =
      (Real.tanh a + Real.tanh b) * (Real.cosh a * Real.cosh b) := by
    rw [Real.sinh_add, Real.tanh_eq_sinh_div_cosh a, Real.tanh_eq_sinh_div_cosh b]
    field_simp [ha, hb]
  have hden : Real.cosh (a + b) =
      (1 + Real.tanh a * Real.tanh b) * (Real.cosh a * Real.cosh b) := by
    rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh a, Real.tanh_eq_sinh_div_cosh b]
    field_simp [ha, hb]
  rw [Real.tanh_eq_sinh_div_cosh (a + b), hnum, hden]
  exact mul_div_mul_right _ _ (mul_ne_zero ha hb)

theorem tanh_sub_exact (a b : ℝ) :
    Real.tanh (a - b) = (Real.tanh a - Real.tanh b) /
      (1 - Real.tanh a * Real.tanh b) := by
  simpa only [sub_eq_add_neg, Real.tanh_neg, mul_neg] using tanh_add_exact a (-b)

noncomputable section

def finiteQ (N : ℕ) (β : ℝ) : ℝ := Real.tanh (β / (N : ℝ))

def localTanh (β m : ℝ) : ℝ := Real.tanh (β * m)

theorem tanh_shift_plus (N : ℕ) (β m : ℝ) :
    Real.tanh (β * (m + 1 / (N : ℝ))) =
      (localTanh β m + finiteQ N β) / (1 + finiteQ N β * localTanh β m) := by
  have h : β * (m + 1 / (N : ℝ)) = β * m + β / (N : ℝ) := by ring
  rw [h, tanh_add_exact]
  simp only [localTanh, finiteQ, mul_comm]

theorem tanh_shift_minus (N : ℕ) (β m : ℝ) :
    Real.tanh (β * (m - 1 / (N : ℝ))) =
      (localTanh β m - finiteQ N β) / (1 - finiteQ N β * localTanh β m) := by
  have h : β * (m - 1 / (N : ℝ)) = β * m - β / (N : ℝ) := by ring
  rw [h, tanh_sub_exact]
  simp only [localTanh, finiteQ, mul_comm]

theorem finiteQ_remainder (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hN : 0 < N) :
    0 ≤ β / (N : ℝ) - finiteQ N β ∧
      β / (N : ℝ) - finiteQ N β ≤ β ^ 3 / (3 * (N : ℝ) ^ 3) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hu : 0 ≤ β / (N : ℝ) := div_nonneg hβ hn.le
  refine ⟨sub_tanh_nonneg _ hu, ?_⟩
  unfold finiteQ
  convert sub_tanh_le_cubic (β / (N : ℝ)) hu using 1
  ring

theorem shift_denominators_pos (N : ℕ) (β m : ℝ) :
    0 < 1 + finiteQ N β * localTanh β m ∧
      0 < 1 - finiteQ N β * localTanh β m := by
  constructor
  · exact tanh_add_denominator_pos (β / (N : ℝ)) (β * m)
  · simpa only [finiteQ, localTanh, Real.tanh_neg, mul_neg, sub_eq_add_neg] using
      tanh_add_denominator_pos (β / (N : ℝ)) (-(β * m))

theorem finite_factor_denominators_pos (N : ℕ) (β m : ℝ) :
    0 < 1 - finiteQ N β * localTanh β m ^ 2 ∧
      0 < 1 - finiteQ N β ^ 2 * localTanh β m ^ 2 := by
  have hq : finiteQ N β < 1 := Real.tanh_lt_one _
  have ht : localTanh β m ^ 2 < 1 := Real.tanh_sq_lt_one _
  have hqt : finiteQ N β * localTanh β m ^ 2 ≤ localTanh β m ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (localTanh β m))]
  obtain ⟨hp, hm⟩ := shift_denominators_pos N β m
  constructor
  · linarith
  · nlinarith only [mul_pos hp hm]

def driftFactor (N : ℕ) (β m : ℝ) : ℝ :=
  (1 + finiteQ N β) * (1 - finiteQ N β * localTanh β m ^ 2) /
    (1 - finiteQ N β ^ 2 * localTanh β m ^ 2)

def effectiveTanh (N : ℕ) (β m : ℝ) : ℝ :=
  (1 - finiteQ N β) * localTanh β m /
    (1 - finiteQ N β * localTanh β m ^ 2)

theorem driftFactor_pos (N : ℕ) (β m : ℝ) : 0 < driftFactor N β m := by
  unfold driftFactor
  obtain ⟨h1, h2⟩ := finite_factor_denominators_pos N β m
  have hq : 0 < 1 + finiteQ N β := by
    have h := Real.neg_one_lt_tanh (β / (N : ℝ))
    change -1 < finiteQ N β at h
    linarith
  exact div_pos (mul_pos hq h1) h2

theorem exactDrift_factorization (N : ℕ) (β m : ℝ) (hN : 0 < N) :
    exactDrift N β m = driftFactor N β m * (effectiveTanh N β m - m) := by
  obtain ⟨hp, hm⟩ := shift_denominators_pos N β m
  obtain ⟨h1, h2⟩ := finite_factor_denominators_pos N β m
  rw [exactDrift_expansion N β m hN, tanh_shift_plus, tanh_shift_minus]
  unfold driftFactor effectiveTanh
  have hp' : 0 < 1 + localTanh β m * finiteQ N β := by nlinarith only [hp]
  have hm' : 0 < 1 - localTanh β m * finiteQ N β := by nlinarith only [hm]
  have h1' : 0 < 1 - localTanh β m ^ 2 * finiteQ N β := by nlinarith only [h1]
  have h2' : 0 < 1 - localTanh β m ^ 2 * finiteQ N β ^ 2 := by nlinarith only [h2]
  field_simp [hp'.ne', hm'.ne', h1'.ne', h2'.ne']
  ring

theorem exactAmplitude_factorization (N : ℕ) (β m : ℝ) (hN : 0 < N) :
    exactAmplitude N β m = driftFactor N β m * (1 - m * effectiveTanh N β m) := by
  obtain ⟨hp, hm⟩ := shift_denominators_pos N β m
  obtain ⟨h1, h2⟩ := finite_factor_denominators_pos N β m
  rw [exactAmplitude_expansion N β m hN, tanh_shift_plus, tanh_shift_minus]
  unfold driftFactor effectiveTanh
  have hp' : 0 < 1 + localTanh β m * finiteQ N β := by nlinarith only [hp]
  have hm' : 0 < 1 - localTanh β m * finiteQ N β := by nlinarith only [hm]
  have h1' : 0 < 1 - localTanh β m ^ 2 * finiteQ N β := by nlinarith only [h1]
  have h2' : 0 < 1 - localTanh β m ^ 2 * finiteQ N β ^ 2 := by nlinarith only [h2]
  field_simp [hp'.ne', hm'.ne', h1'.ne', h2'.ne']
  ring

theorem exactAmplitude_pos (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) : 0 < exactAmplitude N β m := by
  rw [exactAmplitude_expansion N β m hN]
  have hp : 0 < 1 + Real.tanh (β * (m + 1 / (N : ℝ))) := by
    linarith [Real.neg_one_lt_tanh (β * (m + 1 / (N : ℝ)))]
  have hn : 0 < 1 - Real.tanh (β * (m - 1 / (N : ℝ))) := by
    linarith [Real.tanh_lt_one (β * (m - 1 / (N : ℝ)))]
  apply div_pos _ (by norm_num)
  by_cases hlt : m < 1
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hp)
      (mul_nonneg (by linarith) hn.le)
  · have heq : m = 1 := le_antisymm hm1 (le_of_not_gt hlt)
    subst m
    simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hn

theorem effective_denominator_pos (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (hm0 : -1 ≤ m) (hm1 : m ≤ 1) : 0 < 1 - m * effectiveTanh N β m := by
  have h := exactAmplitude_pos N β m hN hm0 hm1
  rw [exactAmplitude_factorization N β m hN] at h
  exact (mul_pos_iff_of_pos_left (driftFactor_pos N β m)).mp h

/-- The exact potential slope in D9, before introducing the potential integral. -/
theorem exact_potential_slope (N : ℕ) (β m : ℝ) (hN : 0 < N)
    (_hm0 : -1 ≤ m) (_hm1 : m ≤ 1) :
    -exactDrift N β m / exactAmplitude N β m =
      (m - effectiveTanh N β m) / (1 - m * effectiveTanh N β m) := by
  rw [exactDrift_factorization N β m hN, exactAmplitude_factorization N β m hN]
  field_simp [ne_of_gt (driftFactor_pos N β m),
    ne_of_gt (effective_denominator_pos N β m hN _hm0 _hm1)]
  ring

end

end CurieWeiss
