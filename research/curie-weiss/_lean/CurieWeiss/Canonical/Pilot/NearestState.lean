module

public import CurieWeiss.Canonical.Interface

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- The canonical well lies strictly inside the positive physical half. -/
theorem s_mem_Ioo (p : Parameters) : s p ∈ Ioo (0 : ℝ) 1 := by
  exact (well_characterization p.delta p.delta_pos p.delta_le).1.1

/-- The original root bounds, consumed through the canonical characterization. -/
theorem s_bounds (p : Parameters) :
    3 * p.delta / (1 + 3 * p.delta) ≤ s p ^ 2 ∧ s p ^ 2 ≤ 3 * p.delta := by
  exact CurieWeiss.curieWeiss_root_bounds p.delta (s p) p.delta_pos
    (s_mem_Ioo p) (well_characterization p.delta p.delta_pos p.delta_le).1.2

theorem s_lt_quarter (p : Parameters) : s p < 1 / 4 := by
  have hs := s_mem_Ioo p
  have hu := (s_bounds p).2
  nlinarith only [hs.1, hu, p.delta_le]

/-- Every physical state belongs to the closed physical coordinate interval. -/
theorem position_bounds (p : Parameters) (i : State p) :
    -1 ≤ position p i ∧ position p i ≤ 1 := by
  have hN : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hi : (i.val : ℝ) ≤ (p.N : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hlo : (0 : ℝ) ≤ 2 * (i.val : ℝ) / (p.N : ℝ) :=
    div_nonneg (by positivity) hN.le
  have hhi : 2 * (i.val : ℝ) / (p.N : ℝ) ≤ 2 :=
    (div_le_iff₀ hN).2 (by linarith only [hi])
  change -1 ≤ 2 * (i.val : ℝ) / (p.N : ℝ) - 1 ∧
    2 * (i.val : ℝ) / (p.N : ℝ) - 1 ≤ 1
  constructor <;> linarith only [hlo, hhi]

/-- At least one nearest state exists; the carrier retains every minimizer. -/
theorem initial_nonempty (p : Parameters) : Nonempty (Initial p) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image
    (Finset.univ : Finset (State p)) (fun j => |position p j + s p|)
    Finset.univ_nonempty
  exact ⟨⟨i, fun j => hi j (Finset.mem_univ j)⟩⟩

/-- Nearest-state rounding is valid for either choice in a tie. -/
theorem initial_rounding (p : Parameters) (i : Initial p) :
    |position p i.val + s p| ≤ 1 / (p.N : ℝ) := by
  have hN : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hq : (0 : ℝ) < 1 / (p.N : ℝ) := one_div_pos.mpr hN
  have hs := s_mem_Ioo p
  have hiN : i.val.val ≤ p.N := Nat.le_of_lt_succ i.val.isLt
  have htwo : 2 / (p.N : ℝ) = 2 * (1 / (p.N : ℝ)) := by ring
  apply abs_le.mpr
  constructor
  · by_contra hbad
    have ht : position p i.val + s p < -(1 / (p.N : ℝ)) := lt_of_not_ge hbad
    have hi_lt : i.val.val < p.N := by
      by_contra hi
      have hi_eq : i.val.val = p.N := by omega
      have hx : position p i.val = 1 := by
        change 2 * (i.val.val : ℝ) / (p.N : ℝ) - 1 = 1
        rw [hi_eq]
        rw [mul_div_cancel_right₀ _ (ne_of_gt hN)]
        norm_num
      rw [hx] at ht
      linarith only [ht, hs.1, hq]
    let j : State p := ⟨i.val.val + 1, by omega⟩
    have hj : position p j + s p = position p i.val + s p + 2 / (p.N : ℝ) := by
      dsimp only [position, CurieWeiss.magnetization, j]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hstrict : |position p j + s p| < |position p i.val + s p| := by
      have htneg : position p i.val + s p < 0 := by linarith only [ht, hq]
      rw [hj, htwo, abs_of_neg htneg]
      apply abs_lt.mpr
      constructor <;> linarith only [ht, hq]
    exact (not_lt_of_ge (i.property j)) hstrict
  · by_contra hbad
    have ht : 1 / (p.N : ℝ) < position p i.val + s p := lt_of_not_ge hbad
    have hi_pos : 0 < i.val.val := by
      by_contra hi
      have hi_eq : i.val.val = 0 := by omega
      have hx : position p i.val = -1 := by
        simp only [position, CurieWeiss.magnetization, hi_eq, Nat.cast_zero,
          mul_zero, zero_div, zero_sub]
      rw [hx] at ht
      linarith only [ht, hs.2, hq]
    let j : State p := ⟨i.val.val - 1, by omega⟩
    have hj : position p j + s p = position p i.val + s p - 2 / (p.N : ℝ) := by
      dsimp only [position, CurieWeiss.magnetization, j]
      rw [Nat.cast_sub (by omega : 1 ≤ i.val.val), Nat.cast_one]
      ring
    have hstrict : |position p j + s p| < |position p i.val + s p| := by
      have htpos : 0 < position p i.val + s p := by linarith only [ht, hq]
      rw [hj, htwo, abs_of_pos htpos]
      apply abs_lt.mpr
      constructor <;> linarith only [ht, hq]
    exact (not_lt_of_ge (i.property j)) hstrict

/-- Evenness makes the absorbing index an actual zero state. -/
theorem two_mul_b (p : Parameters) : 2 * b p = p.N := by
  obtain ⟨n, hn⟩ := p.N_even
  dsimp only [b]
  omega

theorem b_pos (p : Parameters) : 0 < b p := by
  have hb := two_mul_b p
  have hN := p.N_pos
  omega

/-- Negativity is exactly membership below the absorbing index. -/
theorem position_neg_iff_lt_b (p : Parameters) (i : State p) :
    position p i < 0 ↔ i.val < b p := by
  have hN : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hb : (2 : ℝ) * (b p : ℝ) = (p.N : ℝ) := by exact_mod_cast two_mul_b p
  change 2 * (i.val : ℝ) / (p.N : ℝ) - 1 < 0 ↔ i.val < b p
  constructor
  · intro hi
    have hdiv : 2 * (i.val : ℝ) / (p.N : ℝ) < 1 := by linarith only [hi]
    have hi' : 2 * (i.val : ℝ) < (p.N : ℝ) := by
      simpa only [one_mul] using (div_lt_iff₀ hN).mp hdiv
    have hi'' : (i.val : ℝ) < (b p : ℝ) := by linarith only [hi', hb]
    exact_mod_cast hi''
  · intro hi
    have hi' : (i.val : ℝ) < (b p : ℝ) := by exact_mod_cast hi
    have hi'' : 2 * (i.val : ℝ) / (p.N : ℝ) < 1 :=
      (div_lt_iff₀ hN).2 (by linarith only [hi', hb])
    linarith only [hi'']

/-- The standing K≥1 regime places the root farther than half a mesh from zero. -/
theorem one_div_N_lt_s (p : Parameters) (hK : 1 ≤ K p) : 1 / (p.N : ℝ) < s p := by
  have hN : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hq : 1 / (p.N : ℝ) ≤ p.delta ^ 2 :=
    (div_le_iff₀ hN).2 (by simpa only [K, mul_comm] using hK)
  have hδ1 : p.delta < 1 := lt_of_le_of_lt p.delta_le (by norm_num)
  have hδsq : p.delta ^ 2 < p.delta := by
    simpa only [pow_two, mul_one] using
      mul_lt_mul_of_pos_left hδ1 p.delta_pos
  have hden : (0 : ℝ) < 1 + 3 * p.delta := by linarith only [p.delta_pos]
  have hδroot : p.delta ≤ 3 * p.delta / (1 + 3 * p.delta) := by
    apply (le_div_iff₀ hden).2
    calc
      p.delta * (1 + 3 * p.delta) ≤ p.delta * 3 :=
        mul_le_mul_of_nonneg_left (by linarith only [p.delta_le]) p.delta_pos.le
      _ = 3 * p.delta := mul_comm p.delta 3
  have hδs : p.delta ≤ s p ^ 2 := hδroot.trans (s_bounds p).1
  have hs := s_mem_Ioo p
  have hss : s p ^ 2 < s p := by
    simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hs.2 hs.1
  linarith only [hq, hδsq, hδs, hss]

theorem initial_position_neg (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) :
    position p i.val < 0 := by
  have hi := (abs_le.mp (initial_rounding p i)).2
  have hs := one_div_N_lt_s p hK
  linarith only [hi, hs]

theorem initial_lt_b (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) :
    i.val.val < b p :=
  (position_neg_iff_lt_b p i.val).mp (initial_position_neg p i hK)

/-- Shifting the rounded state to its outgoing edge gives the exact R6 interval. -/
theorem initial_midpoint_bounds (p : Parameters) (i : Initial p) :
    -s p ≤ CurieWeiss.edgeMidpoint p.N i.val.val ∧
      CurieWeiss.edgeMidpoint p.N i.val.val ≤ -s p + 2 / (p.N : ℝ) := by
  have hi := abs_le.mp (initial_rounding p i)
  change -s p ≤ position p i.val + 1 / (p.N : ℝ) ∧
    position p i.val + 1 / (p.N : ℝ) ≤ -s p + 2 / (p.N : ℝ)
  rw [show 2 / (p.N : ℝ) = 2 * (1 / (p.N : ℝ)) by ring]
  constructor <;> linarith only [hi.1, hi.2]

/-- Actual edges have exactly the two adjacent magnetization states as cell endpoints. -/
theorem edge_cell_endpoints (p : Parameters) (k : Edge p) :
    CurieWeiss.edgeMidpoint p.N k.val - 1 / (p.N : ℝ) =
      position p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ∧
    CurieWeiss.edgeMidpoint p.N k.val + 1 / (p.N : ℝ) =
      position p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
  constructor
  · change (CurieWeiss.magnetization p.N k.val + 1 / (p.N : ℝ)) -
      1 / (p.N : ℝ) = CurieWeiss.magnetization p.N k.val
    ring
  · dsimp only [position, CurieWeiss.edgeMidpoint, CurieWeiss.magnetization]
    rw [Nat.cast_add, Nat.cast_one]
    ring

/-- The last pre-absorbing edge is centered half a mesh below zero. -/
theorem last_midpoint (p : Parameters) :
    CurieWeiss.edgeMidpoint p.N (b p - 1) = -1 / (p.N : ℝ) := by
  have hb : 1 ≤ b p := b_pos p
  have hbr : (2 : ℝ) * (b p : ℝ) = (p.N : ℝ) := by exact_mod_cast two_mul_b p
  have hN : (p.N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt p.N_pos
  dsimp only [CurieWeiss.edgeMidpoint, CurieWeiss.magnetization]
  rw [Nat.cast_sub hb, Nat.cast_one]
  field_simp [hN]
  linarith only [hbr]

/-- Every edge in the initial-to-zero resistance segment stays in the R6 interval. -/
theorem segment_midpoint_bounds (p : Parameters) (i : Initial p) (k : ℕ)
    (hik : i.val.val ≤ k) (hkb : k < b p) :
    -s p ≤ CurieWeiss.edgeMidpoint p.N k ∧ CurieWeiss.edgeMidpoint p.N k < 0 := by
  have hN : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hik' : (i.val.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  have hki : 2 * (i.val.val : ℝ) / (p.N : ℝ) ≤ 2 * (k : ℝ) / (p.N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hik']) hN.le
  have hlast_nat : k ≤ b p - 1 := by omega
  have hlast' : (k : ℝ) ≤ ((b p - 1 : ℕ) : ℝ) := by exact_mod_cast hlast_nat
  have hklast : 2 * (k : ℝ) / (p.N : ℝ) ≤
      2 * ((b p - 1 : ℕ) : ℝ) / (p.N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hlast']) hN.le
  have hi := (initial_midpoint_bounds p i).1
  have hlast := last_midpoint p
  rw [neg_div] at hlast
  have hq : (0 : ℝ) < 1 / (p.N : ℝ) := one_div_pos.mpr hN
  dsimp only [CurieWeiss.edgeMidpoint, CurieWeiss.magnetization] at hi hlast ⊢
  constructor
  · linarith only [hi, hki]
  · linarith only [hklast, hlast, hq]

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
