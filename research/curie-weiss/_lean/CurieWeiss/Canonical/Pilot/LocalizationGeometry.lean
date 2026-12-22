module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.Canonical.Pilot.NearestState

open Set Filter MeasureTheory
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- Positivity of the literal Gaussian width. -/
theorem w_pos (p : Parameters) : 0 < w p := by
  unfold w
  exact one_div_pos.mpr (Real.sqrt_pos_of_pos (mul_pos (by exact_mod_cast p.N_pos) p.delta_pos))

/-- The literal width agrees with the barrier-scale expression. -/
theorem w_eq_sqrt_delta_div_sqrt_K (p : Parameters) :
    w p = Real.sqrt p.delta / Real.sqrt (K p) := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hr := Real.sqrt_pos_of_pos p.delta_pos
  have hnr := Real.sqrt_pos_of_pos hn
  have hsq := Real.sq_sqrt p.delta_pos.le
  have hk : Real.sqrt (K p) = Real.sqrt (p.N : ℝ) * p.delta := by
    rw [K, Real.sqrt_mul hn.le, Real.sqrt_sq p.delta_pos.le]
  rw [hk, w, Real.sqrt_mul hn.le]
  field_simp [hr.ne', hnr.ne', p.delta_pos.ne']
  nlinarith only [hsq]

/-- The inverse mesh size is controlled by the barrier assumption. -/
theorem one_div_N_le_delta_sq (p : Parameters) (hK : 1 ≤ K p) :
    1 / (p.N : ℝ) ≤ p.delta ^ 2 := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  exact (div_le_iff₀ hn).2 (by simpa only [K, mul_comm] using hK)

/-- Root and rounding bounds with constants independent of the parameters. -/
theorem localization_root_rounding_bounds (p : Parameters) (hK : 1 ≤ K p) :
    Real.sqrt p.delta ≤ s p ∧ s p ≤ 7 / 4 * Real.sqrt p.delta ∧
      1 / (p.N : ℝ) ≤ Real.sqrt p.delta / 4 := by
  have hr := Real.sqrt_pos_of_pos p.delta_pos
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrsmall : Real.sqrt p.delta ≤ 1 / 10 := by nlinarith only [hr2, p.delta_le, hr]
  have hs := s_mem_Ioo p
  have hb := s_bounds p
  have hd : 0 < 1 + 3 * p.delta := by linarith only [p.delta_pos]
  have hlo : p.delta ≤ 3 * p.delta / (1 + 3 * p.delta) := by
    apply (le_div_iff₀ hd).2
    have hmul := mul_le_mul_of_nonneg_left p.delta_le p.delta_pos.le
    nlinarith only [hmul, p.delta_pos]
  have hslo : Real.sqrt p.delta ≤ s p := by nlinarith only [hlo.trans hb.1, hr2, hr, hs.1]
  have hshi : s p ≤ 7 / 4 * Real.sqrt p.delta := by nlinarith only [hb.2, hr2, hr, hs.1]
  have hd1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hd2 : p.delta ^ 2 ≤ p.delta := by nlinarith only [mul_nonneg p.delta_pos.le (sub_nonneg.mpr hd1)]
  have hdr : p.delta ≤ Real.sqrt p.delta / 4 := by
    nlinarith only [hr2, mul_nonneg hr.le (sub_nonneg.mpr hrsmall)]
  exact ⟨hslo, hshi, (one_div_N_le_delta_sq p hK).trans (hd2.trans hdr)⟩

/-- Uniform nearest-start coordinates, valid for every minimizer in a tie. -/
theorem initial_position_sqrt_bounds (p : Parameters) (hK : 1 ≤ K p) (i : Initial p) :
    |position p i.val| ≤ 2 * Real.sqrt p.delta ∧
      (1 / 2 : ℝ) * Real.sqrt p.delta ≤ |position p i.val| := by
  have hb := localization_root_rounding_bounds p hK
  have hi := abs_le.mp (initial_rounding p i)
  have hneg := initial_position_neg p i hK
  rw [abs_of_neg hneg]
  constructor <;> linarith only [hb.1, hb.2.1, hb.2.2, hi.1, hi.2]

/-- The mesh is no larger than one Gaussian width throughout the barrier regime. -/
theorem h_div_w_le_one (p : Parameters) (hK : 1 ≤ K p) : h p / w p ≤ 1 := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hn1 : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hroot := Real.sqrt_pos_of_pos (mul_pos hn p.delta_pos)
  have hroot2 := Real.sq_sqrt (mul_pos hn p.delta_pos).le
  have hsmall : 2 * Real.sqrt ((p.N : ℝ) * p.delta) ≤ (p.N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left p.delta_le hn.le
    have hnn := mul_le_mul_of_nonneg_left hn1 hn.le
    nlinarith only [hroot2, hroot, hm, hnn]
  have hw : h p ≤ w p := by
    unfold h w
    apply (div_le_div_iff₀ hn hroot).2
    simpa only [one_mul] using hsmall
  exact (div_le_iff₀ (w_pos p)).2 (by simpa only [one_mul] using hw)

/-- Literal finite-size parameter bounds, without an asymptotic replacement. -/
theorem q_bounds (p : Parameters) (hK : 1 ≤ K p) :
    0 < q p ∧ q p ≤ (1 + p.delta) / (p.N : ℝ) ∧ q p < 1 / 1000 := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hb : 0 < 1 + p.delta := by linarith only [p.delta_pos]
  have hu : 0 < (1 + p.delta) / (p.N : ℝ) := div_pos hb hn
  have hq : 0 < q p := by
    unfold q
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hu])))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hqu : q p ≤ (1 + p.delta) / (p.N : ℝ) := CurieWeiss.tanh_le_self _ hu.le
  have hinv := one_div_N_le_delta_sq p hK
  have hd2 : p.delta ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ p.delta_pos.le p.delta_le 2
  have hprod := mul_le_mul_of_nonneg_left (hinv.trans hd2) hb.le
  have hlast : (1 + p.delta) / (p.N : ℝ) < 1 / 1000 := by
    rw [div_eq_mul_one_div]
    nlinarith only [hprod, p.delta_le]
  exact ⟨hq, hqu, hqu.trans_lt hlast⟩

/-- The localization strip stays in the negative physical half. -/
theorem localization_strip_bounds (p : Parameters) (hK : 16 ≤ K p) (x : ℝ)
    (hx : |x + s p| ≤ w p) : -1 ≤ x ∧ x ≤ 0 := by
  have hk1 : 1 ≤ K p := le_trans (by norm_num) hK
  have hb := localization_root_rounding_bounds p hk1
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrsmall : Real.sqrt p.delta ≤ 1 / 10 := by nlinarith only [hr2, p.delta_le, hr]
  have hks : 4 ≤ Real.sqrt (K p) := by
    exact (Real.le_sqrt' (by norm_num)).2 (by norm_num; exact hK)
  have hw : w p ≤ Real.sqrt p.delta / 4 := by
    rw [w_eq_sqrt_delta_div_sqrt_K]
    exact div_le_div_of_nonneg_left hr (by norm_num) hks
  have hxa := abs_le.mp hx
  constructor <;> linarith only [hxa.1, hxa.2, hw, hb.1, hb.2.1, hrsmall]

/-- Every segment used by the centered phase comparison stays in its analytic window. -/
theorem localization_segment_bounds (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x center : ℝ)
    (hx : (center = -s p ∧ |x + s p| ≤ Real.sqrt p.delta / 4) ∨
      (center = 0 ∧ position p i.val ≤ x ∧ x ≤ 0))
    (y : ℝ) (hy0 : min center x ≤ y) (hy1 : y ≤ max center x) :
    |y| ≤ 2 * Real.sqrt p.delta := by
  have hb := localization_root_rounding_bounds p hK
  have hr := Real.sqrt_nonneg p.delta
  have hc : |center| ≤ 2 * Real.sqrt p.delta ∧ |x| ≤ 2 * Real.sqrt p.delta := by
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hix, hx0⟩
    · have hxa := abs_le.mp hx
      rw [abs_neg, abs_of_pos (s_mem_Ioo p).1]
      constructor
      · linarith only [hb.2.1, hr]
      · apply abs_le.mpr
        constructor <;> linarith only [hxa.1, hxa.2, hb.1, hb.2.1, hr]
    · have hi := abs_le.mp (initial_position_sqrt_bounds p hK i).1
      constructor
      · simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr
      · exact abs_le.mpr ⟨hi.1.trans hix, hx0.trans (by positivity)⟩
  exact abs_le.mpr
    ⟨(le_min (abs_le.mp hc.1).1 (abs_le.mp hc.2).1).trans hy0,
      hy1.trans (max_le (abs_le.mp hc.1).2 (abs_le.mp hc.2).2)⟩

/-- The complete uniform width, mesh, finite-q, nearest-start and segment geometry. -/
theorem localization_window_geometry :
    ∃ c : ℝ, 0 < c ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧
      ∀ p : Parameters, K0 ≤ K p →
        0 < w p ∧ w p = Real.sqrt p.delta / Real.sqrt (K p) ∧
        w p ≤ Real.sqrt p.delta ∧ h p / w p ≤ 1 ∧
        0 < q p ∧ q p ≤ (1 + p.delta) / (p.N : ℝ) ∧ q p < 1 / 1000 ∧
        (∀ i : Initial p, |position p i.val| ≤ 2 * Real.sqrt p.delta ∧
          c * Real.sqrt p.delta ≤ |position p i.val|) ∧
        (∀ x : ℝ, |x + s p| ≤ w p → -1 ≤ x ∧ x ≤ 0) ∧
        (∀ (i : Initial p) (x center : ℝ),
          ((center = -s p ∧ |x + s p| ≤ Real.sqrt p.delta / 4) ∨
            (center = 0 ∧ position p i.val ≤ x ∧ x ≤ 0)) →
          ∀ y : ℝ, min center x ≤ y → y ≤ max center x →
            |y| ≤ 2 * Real.sqrt p.delta) := by
  refine ⟨1 / 2, by norm_num, 16, by norm_num, ?_⟩
  intro p hp
  have hk1 : 1 ≤ K p := le_trans (by norm_num) hp
  have hks : 1 ≤ Real.sqrt (K p) := by
    exact (Real.le_sqrt' (by norm_num)).2 (by norm_num; exact hk1)
  have hw : w p ≤ Real.sqrt p.delta := by
    rw [w_eq_sqrt_delta_div_sqrt_K]
    exact div_le_self (Real.sqrt_nonneg _) hks
  obtain ⟨hq0, hqu, hql⟩ := q_bounds p hk1
  exact ⟨w_pos p, w_eq_sqrt_delta_div_sqrt_K p, hw, h_div_w_le_one p hk1,
    hq0, hqu, hql, initial_position_sqrt_bounds p hk1,
    localization_strip_bounds p hp, localization_segment_bounds p hk1⟩
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
