module

public import CurieWeiss.StirlingRemainder

/-!
Uniform local binomial Stirling-error bound for direct (6)-(7).

When both factorial indices are at least N/4, the three explicit
Stirling bounds imply an error at most 1/N. These integer window
conditions still need to be derived from the actual well/saddle windows
when proving the complete amplitude identities.
-/

@[expose] public section

set_option autoImplicit false

namespace CurieWeiss

noncomputable section

def binomialLogRemainder (N k : ℕ) : ℝ :=
  stirlingLogRemainder N - stirlingLogRemainder k - stirlingLogRemainder (N - k)

theorem binomialLogRemainder_sharp_bound (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (hkN : k < N)
    (hquarter : N ≤ 4 * k) (hquarter' : N ≤ 4 * (N - k)) :
    |binomialLogRemainder N k| ≤ 3 / (4 * (N : ℝ)) := by
  have hl : 0 < N - k := Nat.sub_pos_of_lt hkN
  have hnr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkr : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlr : 0 < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr hl
  have hq : (N : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hquarter
  have hq' : (N : ℝ) ≤ 4 * ((N - k : ℕ) : ℝ) := by exact_mod_cast hquarter'
  obtain ⟨hn0, hn1⟩ := stirlingLogRemainder_bounds N hN
  obtain ⟨hk0, hk1⟩ := stirlingLogRemainder_bounds k hk
  obtain ⟨hl0, hl1⟩ := stirlingLogRemainder_bounds (N - k) hl
  have hrecip : 1 / (12 * (k : ℝ)) ≤ 4 / (12 * (N : ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hkr) (mul_pos (by norm_num) hnr)).2
    nlinarith only [hq]
  have hrecip' : 1 / (12 * ((N - k : ℕ) : ℝ)) ≤ 4 / (12 * (N : ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hlr) (mul_pos (by norm_num) hnr)).2
    nlinarith only [hq']
  have ha : |binomialLogRemainder N k| ≤
      stirlingLogRemainder N + stirlingLogRemainder k + stirlingLogRemainder (N - k) := by
    unfold binomialLogRemainder
    apply abs_le.mpr
    constructor <;> linarith only [hn0, hk0, hl0]
  calc
    _ ≤ stirlingLogRemainder N + stirlingLogRemainder k + stirlingLogRemainder (N - k) := ha
    _ ≤ 1 / (12 * (N : ℝ)) + 4 / (12 * (N : ℝ)) + 4 / (12 * (N : ℝ)) :=
      add_le_add (add_le_add hn1 (le_trans hk1 hrecip)) (le_trans hl1 hrecip')
    _ = 3 / (4 * (N : ℝ)) := by ring

theorem binomialLogRemainder_bound (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (hkN : k < N)
    (hquarter : N ≤ 4 * k) (hquarter' : N ≤ 4 * (N - k)) :
    |binomialLogRemainder N k| ≤ 1 / (N : ℝ) := by
  have h := binomialLogRemainder_sharp_bound N k hN hk hkN hquarter hquarter'
  have hnr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine le_trans h ?_
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hnr) hnr).2
  nlinarith only [hnr]

end

end CurieWeiss
