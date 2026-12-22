module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.Canonical.Pilot.NearestState
public import CurieWeiss.PotentialCalculus
public import CurieWeiss.PhaseSymmetry

open Set Filter MeasureTheory
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- The signed cubic tanh remainder, for the two centers in direct (13). -/
theorem centered_tanh_abs_bounds (u : ℝ) :
    |Real.tanh u| ≤ |u| ∧ |Real.tanh u - u| ≤ |u| ^ 3 / 3 := by
  by_cases hu : 0 ≤ u
  · have ht := CurieWeiss.tanh_nonneg_of_nonneg u hu
    have hle := CurieWeiss.tanh_le_self u hu
    constructor
    · simpa only [abs_of_nonneg ht, abs_of_nonneg hu] using hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hu]
      simpa only [neg_sub] using CurieWeiss.sub_tanh_le_cubic u hu
  · have hu' : 0 ≤ -u := (neg_pos.mpr (lt_of_not_ge hu)).le
    have ht := CurieWeiss.tanh_nonneg_of_nonneg (-u) hu'
    have hle := CurieWeiss.tanh_le_self (-u) hu'
    have hgap := CurieWeiss.sub_tanh_le_cubic (-u) hu'
    rw [Real.tanh_neg] at ht hle hgap
    have hun : u ≤ 0 := le_of_lt (lt_of_not_ge hu)
    have htn : Real.tanh u ≤ 0 := by linarith only [ht]
    constructor
    · rw [abs_of_nonpos htn, abs_of_nonpos hun]
      exact hle
    · rw [abs_of_nonneg (by linarith only [hle] : 0 ≤ Real.tanh u - u),
        abs_of_nonpos hun]
      linarith only [hgap]

/-- The existing entropy-slope derivative estimate on the source's small region. -/
theorem centered_thermodynamicSlope_derivative_bounds (p : Parameters) (y : ℝ)
    (hy : |y| ≤ 2 * Real.sqrt p.delta) :
    y ∈ Ioo (-1 : ℝ) 1 ∧
      |1 / (1 - y ^ 2) - (1 + p.delta)| ≤ 6 * p.delta := by
  have hδ := p.delta_pos
  have hsq := Real.sq_sqrt p.delta_pos.le
  have hy2 : y ^ 2 ≤ 4 * p.delta := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hh
    nlinarith only [hh, hsq]
  have hden : 0 < 1 - y ^ 2 := by nlinarith only [hy2, p.delta_le]
  have hmem : y ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith only [hy2, p.delta_le, sq_nonneg y]
  refine ⟨hmem, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh : 1 ≤ 1 / (1 - y ^ 2) :=
      (le_div_iff₀ hden).2 (by nlinarith only [sq_nonneg y])
    linarith only [hh, p.delta_pos]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hden).2
    have hsmall : 0 ≤ p.delta * (1 - 28 * p.delta) :=
      mul_nonneg p.delta_pos.le (by linarith only [p.delta_le])
    nlinarith only [hy2, p.delta_pos, hsmall,
      mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 7 * p.delta)]

/-- The actual entropy slope is uniformly 6δ-Lipschitz on the source segment. -/
theorem centered_thermodynamicSlope_lipschitz (p : Parameters) (a b : ℝ)
    (ha : |a| ≤ 2 * Real.sqrt p.delta) (hb : |b| ≤ 2 * Real.sqrt p.delta) :
    |CurieWeiss.thermodynamicSlope (1 + p.delta) b -
      CurieWeiss.thermodynamicSlope (1 + p.delta) a| ≤
        (6 * p.delta) * |b - a| := by
  let S := Icc (-(2 * Real.sqrt p.delta)) (2 * Real.sqrt p.delta)
  have hd (y : ℝ) (hy : y ∈ S) :
      y ∈ Ioo (-1 : ℝ) 1 ∧
      |1 / (1 - y ^ 2) - (1 + p.delta)| ≤ 6 * p.delta :=
    centered_thermodynamicSlope_derivative_bounds p y (abs_le.mpr hy)
  have hder (y : ℝ) (hy : y ∈ S) :
      HasDerivWithinAt (CurieWeiss.thermodynamicSlope (1 + p.delta))
        (1 / (1 - y ^ 2) - (1 + p.delta)) S y := by
    convert ((CurieWeiss.hasDerivAt_artanh_exact y (hd y hy).1).sub
      ((hasDerivAt_id y).const_mul (1 + p.delta))).hasDerivWithinAt using 1
    · rfl
    · simp only [mul_one]
  have hbound (y : ℝ) (hy : y ∈ S) :
      ‖1 / (1 - y ^ 2) - (1 + p.delta)‖ ≤ 6 * p.delta := by
    simpa only [Real.norm_eq_abs] using (hd y hy).2
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc _ _) (abs_le.mp ha) (abs_le.mp hb)

/-- Both source centers are exact zeros of F', through the canonical root. -/
theorem centered_thermodynamicSlope_zero (p : Parameters) (center : ℝ)
    (hc : center = -s p ∨ center = 0) :
    CurieWeiss.thermodynamicSlope (1 + p.delta) center = 0 := by
  rcases hc with rfl | rfl
  · have hs := s_mem_Ioo p
    have hr : Real.artanh (s p) = (1 + p.delta) * s p :=
      (well_characterization p.delta p.delta_pos p.delta_le).1.2
    have ht : Real.tanh ((1 + p.delta) * (-s p)) = -s p := by
      rw [mul_neg, Real.tanh_neg, ← hr]
      exact congrArg Neg.neg (Real.tanh_artanh ⟨by linarith only [hs.1], hs.2⟩)
    have hroot : Real.artanh (-s p) = (1 + p.delta) * (-s p) := by
      have hh := congrArg Real.artanh ht
      rw [Real.artanh_tanh] at hh
      exact hh.symm
    exact sub_eq_zero.mpr hroot
  · simp only [CurieWeiss.thermodynamicSlope, Real.artanh_zero, mul_zero, sub_self]

/-- The exact windows in direct (13) have both endpoints in the source's small region. -/
theorem centered_source_endpoints (p : Parameters) (i : Initial p) (hK : 1 ≤ K p)
    (x center : ℝ)
    (hx : (center = -s p ∧ |x + s p| ≤ Real.sqrt p.delta / 4) ∨
      (center = 0 ∧ position p i.val ≤ x ∧ x ≤ 0)) :
    |center| ≤ 2 * Real.sqrt p.delta ∧ |x| ≤ 2 * Real.sqrt p.delta := by
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hs := s_mem_Ioo p
  have hs2 := (s_bounds p).2
  have hsbound : s p ≤ (7 / 4 : ℝ) * Real.sqrt p.delta := by
    nlinarith only [hr, hr2, hs.1, hs2]
  have hN : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hmesh : 1 / (p.N : ℝ) ≤ p.delta ^ 2 :=
    (div_le_iff₀ hN).2 (by simpa only [K, mul_comm] using hK)
  have hδr : p.delta ≤ Real.sqrt p.delta := by
    nlinarith only [hr, hr2, p.delta_pos, p.delta_le]
  have hsmall : p.delta ^ 2 ≤ Real.sqrt p.delta / 4 := by
    nlinarith only [hδr, p.delta_pos, p.delta_le]
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hxlo, hxhi⟩
  · constructor
    · rw [abs_neg, abs_of_pos hs.1]
      linarith only [hsbound, hr]
    · have hxabs := abs_le.mp hx
      apply abs_le.mpr
      constructor <;> linarith only [hxabs.1, hxabs.2, hsbound, hr, hs.1]
  · constructor
    · simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr
    · have hi := (abs_le.mp (initial_rounding p i)).1
      rw [abs_of_nonpos hxhi]
      linarith only [hi, hxlo, hmesh, hsmall, hsbound]

/-- Segment geometry needed by the actual derivative estimate, including both orientations. -/
theorem centered_segment_bounds (a b y R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hy : y ∈ Icc (min a b) (max a b)) :
    |y| ≤ R ∧ |y - a| ≤ |b - a| := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hy
    constructor
    · exact abs_le.mpr ⟨ha'.1.trans hy.1, hy.2.trans hb'.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hab)]
      exact sub_le_sub_right hy.2 a
  · rw [min_eq_right hba, max_eq_left hba] at hy
    constructor
    · exact abs_le.mpr ⟨hb'.1.trans hy.1, hy.2.trans ha'.2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith only [hy.1]

/-- The exact finite-N q and eta difference, with constants uniform before p. -/
theorem centered_q_bounds (p : Parameters) (hK : 1 ≤ K p) :
    0 ≤ CurieWeiss.finiteQ p.N (1 + p.delta) ∧
    CurieWeiss.finiteQ p.N (1 + p.delta) ≤ 1 / 1000 ∧
    |CurieWeiss.finiteQ p.N (1 + p.delta) - (1 + p.delta) / (p.N : ℝ)| ≤
      1 / (p.N : ℝ) ^ 3 := by
  have hn : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hβ : 0 ≤ 1 + p.delta := by linarith only [p.delta_pos]
  have heta : 0 ≤ (1 + p.delta) / (p.N : ℝ) := div_nonneg hβ hn.le
  have hq0 : 0 ≤ CurieWeiss.finiteQ p.N (1 + p.delta) :=
    CurieWeiss.tanh_nonneg_of_nonneg _ heta
  have hqle : CurieWeiss.finiteQ p.N (1 + p.delta) ≤ (1 + p.delta) / (p.N : ℝ) :=
    CurieWeiss.tanh_le_self _ heta
  have hmesh : 1 / (p.N : ℝ) ≤ p.delta ^ 2 :=
    (div_le_iff₀ hn).2 (by simpa only [K, mul_comm] using hK)
  have hη : (1 + p.delta) / (p.N : ℝ) ≤ 1 / 1000 := by
    have hm := mul_le_mul_of_nonneg_left hmesh hβ
    have hd2 : p.delta ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ p.delta_pos.le p.delta_le 2
    have hm' := mul_le_mul_of_nonneg_right (by linarith only [p.delta_le] : 1 + p.delta ≤ 2)
      (sq_nonneg p.delta)
    rw [mul_one_div] at hm
    nlinarith only [hm, hm', hd2]
  have hr := CurieWeiss.finiteQ_remainder p.N (1 + p.delta) hβ p.N_pos
  have hβ3 : (1 + p.delta) ^ 3 ≤ 3 := by
    have hh := pow_le_pow_left₀ hβ (by linarith only [p.delta_le] : 1 + p.delta ≤ 4 / 3) 3
    norm_num at hh
    linarith only [hh]
  refine ⟨hq0, hqle.trans hη, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hqle), neg_sub]
  calc
    _ ≤ (1 + p.delta) ^ 3 / (3 * (p.N : ℝ) ^ 3) := hr.2
    _ = ((1 + p.delta) ^ 3 / 3) / (p.N : ℝ) ^ 3 := by ring
    _ ≤ 1 / (p.N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (by linarith only [hβ3]) (pow_nonneg hn.le 3)

/-- Direct (5) bounded on the actual source segment, before integrating (13). -/
theorem centered_phase_derivative_bound (p : Parameters) (hK : 1 ≤ K p)
    (center y d : ℝ) (hc : |center| ≤ 2 * Real.sqrt p.delta)
    (hy : |y| ≤ 2 * Real.sqrt p.delta)
    (hz0 : CurieWeiss.thermodynamicSlope (1 + p.delta) center = 0)
    (hyd : |y - center| ≤ d) :
    ∃ D : ℝ,
      HasDerivAt (fun u => CurieWeiss.adjustedPotential p.N (1 + p.delta)
        (CurieWeiss.exactPotential p.N (1 + p.delta)) u -
          CurieWeiss.entropyPotential (1 + p.delta) u) D y ∧
      |D| ≤ 200 * (p.delta ^ 3 * d ^ 3 +
        CurieWeiss.finiteQ p.N (1 + p.delta) * p.delta ^ 2 * Real.sqrt p.delta * d ^ 2 +
        CurieWeiss.finiteQ p.N (1 + p.delta) ^ 2 * p.delta ^ 2 * d +
        (1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta) := by
  have hδ := p.delta_pos
  let Q := CurieWeiss.finiteQ p.N (1 + p.delta)
  let t := CurieWeiss.localTanh (1 + p.delta) y
  let z := CurieWeiss.reducedSlope (1 + p.delta) y
  let f := CurieWeiss.thermodynamicSlope (1 + p.delta) y
  let E := (1 + p.delta) / (p.N : ℝ)
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hd : 0 ≤ d := (abs_nonneg _).trans hyd
  have hy2 : y ^ 2 ≤ 4 * p.delta := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hh
    nlinarith only [hh, hr2]
  have hym : y ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith only [hy2, p.delta_le, sq_nonneg y]
  have hz : z = Real.tanh f := CurieWeiss.reducedSlope_eq_tanh _ _ hym
  have hf : |f| ≤ 6 * p.delta * d := by
    have hh := centered_thermodynamicSlope_lipschitz p center y hc hy
    rw [hz0, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hyd (by positivity))
  have ht : |t| ≤ 4 * Real.sqrt p.delta := by
    calc
      |t| ≤ |(1 + p.delta) * y| := (centered_tanh_abs_bounds _).1
      _ = (1 + p.delta) * |y| := by rw [abs_mul, abs_of_nonneg (by linarith only [p.delta_pos])]
      _ ≤ 2 * (2 * Real.sqrt p.delta) :=
        mul_le_mul (by linarith only [p.delta_le]) hy (abs_nonneg y) (by norm_num)
      _ = _ := by ring
  have ht1 : |t| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hzf : |z| ≤ |f| := by rw [hz]; exact (centered_tanh_abs_bounds _).1
  have hzb : |z| ≤ 6 * p.delta * d := hzf.trans hf
  have hz1 : |z| ≤ 1 := by rw [hz]; exact (Real.abs_tanh_lt_one _).le
  have hz2 : z ^ 2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg z) hz1 2
    simpa only [sq_abs, one_pow] using hh
  have hq := centered_q_bounds p hK
  have hQ : 0 ≤ Q := hq.1
  have hQsmall : Q ≤ 1 / 1000 := hq.2.1
  have hgap : |Q - E| ≤ 1 / (p.N : ℝ) ^ 3 := hq.2.2
  have hQt : |Q * t * z| ≤ 1 / 1000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hQ]
    calc
      Q * |t| * |z| ≤ Q * 1 * 1 := by gcongr
      _ ≤ 1 / 1000 := by simpa only [mul_one] using hQsmall
  have hden : 1 / 2 ≤ 1 + Q * t * z := by
    have hh := (abs_le.mp hQt).1
    linarith only [hh]
  have hdenpos : 0 < 1 + Q * t * z := by linarith only [hden]
  have hA : |z - f| ≤ 72 * p.delta ^ 3 * d ^ 3 := by
    have hh : |z - f| ≤ |f| ^ 3 / 3 := by rw [hz]; exact (centered_tanh_abs_bounds f).2
    calc
      _ ≤ |f| ^ 3 / 3 := hh
      _ ≤ (6 * p.delta * d) ^ 3 / 3 := by gcongr
      _ = _ := by ring
  have hB : |(Q - E) * t| ≤ 4 * ((1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (p.N : ℝ) ^ 3) * (4 * Real.sqrt p.delta) :=
        mul_le_mul hgap ht (abs_nonneg t) (by positivity)
      _ = _ := by ring
  have hC : |Q * t * z ^ 2| ≤
      144 * (Q * p.delta ^ 2 * Real.sqrt p.delta * d ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hQ, abs_of_nonneg (sq_nonneg z)]
    calc
      _ = Q * |t| * |z| ^ 2 := by rw [sq_abs]
      _ ≤ Q * (4 * Real.sqrt p.delta) * (6 * p.delta * d) ^ 2 := by gcongr
      _ = _ := by ring
  have hD : |Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z)| ≤
      192 * (Q ^ 2 * p.delta ^ 2 * d) := by
    rw [abs_div, abs_of_pos hdenpos, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg Q), abs_of_nonneg (sq_nonneg t),
      abs_of_nonneg (sub_nonneg.mpr hz2)]
    apply (div_le_iff₀ hdenpos).2
    have hn : Q ^ 2 * t ^ 2 * |z| * (1 - z ^ 2) ≤
        96 * (Q ^ 2 * p.delta ^ 2 * d) := by
      have ht2 : t ^ 2 ≤ (4 * Real.sqrt p.delta) ^ 2 := by
        have hh := pow_le_pow_left₀ (abs_nonneg t) ht 2
        simpa only [sq_abs] using hh
      have hfirst : Q ^ 2 * t ^ 2 * |z| ≤
          Q ^ 2 * (4 * Real.sqrt p.delta) ^ 2 * (6 * p.delta * d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht2 (sq_nonneg Q)) hzb
          (abs_nonneg z) (mul_nonneg (sq_nonneg Q) (sq_nonneg _))
      calc
        _ ≤ Q ^ 2 * (4 * Real.sqrt p.delta) ^ 2 *
            (6 * p.delta * d) * 1 :=
          mul_le_mul hfirst (by nlinarith only [sq_nonneg z])
            (sub_nonneg.mpr hz2) (by positivity)
        _ = _ := by rw [mul_pow, hr2]; ring
    have hm := mul_le_mul_of_nonneg_left hden
      (by positivity : 0 ≤ 192 * (Q ^ 2 * p.delta ^ 2 * d))
    linarith only [hn, hm]
  refine ⟨(z - f) + (Q - E) * t - Q * t * z ^ 2 -
    Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z), ?_, ?_⟩
  · exact CurieWeiss.hasDerivAt_adjusted_phase_difference p.N (1 + p.delta) y p.N_pos hym
  · have htri : |(z - f) + (Q - E) * t - Q * t * z ^ 2 -
        Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z)| ≤
        |z - f| + |(Q - E) * t| + |Q * t * z ^ 2| +
        |Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z)| := by
      calc
        _ ≤ |(z - f) + (Q - E) * t - Q * t * z ^ 2| +
            |Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z)| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le
            ((z - f) + (Q - E) * t - Q * t * z ^ 2)
            (Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z))
        _ ≤ (|(z - f) + (Q - E) * t| + |Q * t * z ^ 2|) +
            |Q ^ 2 * t ^ 2 * z * (1 - z ^ 2) / (1 + Q * t * z)| := by
          apply add_le_add _ le_rfl
          simpa only [Real.norm_eq_abs] using norm_sub_le
            ((z - f) + (Q - E) * t) (Q * t * z ^ 2)
        _ ≤ _ := add_le_add (add_le_add
          (abs_add_le (z - f) ((Q - E) * t)) le_rfl) le_rfl
    have hδ3 : 0 ≤ p.delta ^ 3 * d ^ 3 := by positivity
    have hqt : 0 ≤ Q * p.delta ^ 2 * Real.sqrt p.delta * d ^ 2 := by positivity
    have hqz : 0 ≤ Q ^ 2 * p.delta ^ 2 * d := by positivity
    have hrem : 0 ≤ (1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta := by positivity
    change _ ≤ 200 * (p.delta ^ 3 * d ^ 3 + Q * p.delta ^ 2 * Real.sqrt p.delta * d ^ 2 +
      Q ^ 2 * p.delta ^ 2 * d + (1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta)
    linarith only [htri, hA, hB, hC, hD, hδ3, hqt, hqz, hrem]

/-- The actual joint centered phase estimate, direct equation (13). -/
theorem centered_phase_comparison :
    ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧
      ∀ p : Parameters, K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (1 + p.delta)
        let UP : ℝ → ℝ := CurieWeiss.adjustedPotential p.N (1 + p.delta)
          (CurieWeiss.exactPotential p.N (1 + p.delta))
        ∀ (i : Initial p) (x center : ℝ),
          ((center = -s p ∧ |x + s p| ≤ Real.sqrt p.delta / 4) ∨
            (center = 0 ∧ position p i.val ≤ x ∧ x ≤ 0)) →
          |(UP x - UP center) - (FP x - FP center)| ≤
            C * (p.delta ^ 3 * |x - center| ^ 4 +
              q p * p.delta ^ 2 * Real.sqrt p.delta * |x - center| ^ 3 +
              q p ^ 2 * p.delta ^ 2 * (x - center) ^ 2 +
              (1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta * |x - center|) := by
  refine ⟨200, by norm_num, 1, by norm_num, ?_⟩
  intro p hK FP UP i x center hx
  obtain ⟨hc, hxb⟩ := centered_source_endpoints p i hK x center hx
  have hzero : CurieWeiss.thermodynamicSlope (1 + p.delta) center = 0 :=
    centered_thermodynamicSlope_zero p center (by
      rcases hx with hx | hx
      · exact Or.inl hx.1
      · exact Or.inr hx.1)
  let G : ℝ → ℝ := fun u => UP u - FP u
  let S := Icc (min center x) (max center x)
  let B : ℝ := 200 * (p.delta ^ 3 * |x - center| ^ 3 +
    CurieWeiss.finiteQ p.N (1 + p.delta) * p.delta ^ 2 * Real.sqrt p.delta * |x - center| ^ 2 +
    CurieWeiss.finiteQ p.N (1 + p.delta) ^ 2 * p.delta ^ 2 * |x - center| +
    (1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta)
  have hlocal (y : ℝ) (hy : y ∈ S) :
      ∃ D : ℝ, HasDerivAt G D y ∧ |D| ≤ B := by
    have hyb := centered_segment_bounds center x y (2 * Real.sqrt p.delta) hc hxb hy
    exact centered_phase_derivative_bound p hK center y |x - center| hc hyb.1 hzero hyb.2
  have hder (y : ℝ) (hy : y ∈ S) : HasDerivWithinAt G (deriv G y) S y := by
    obtain ⟨D, hD, _⟩ := hlocal y hy
    rw [hD.deriv]
    exact hD.hasDerivWithinAt
  have hbound (y : ℝ) (hy : y ∈ S) : ‖deriv G y‖ ≤ B := by
    obtain ⟨D, hD, hb⟩ := hlocal y hy
    rw [hD.deriv, Real.norm_eq_abs]
    exact hb
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc _ _) (show center ∈ S from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show x ∈ S from ⟨min_le_right _ _, le_max_right _ _⟩)
  have heq : G x - G center = (UP x - UP center) - (FP x - FP center) := by
    dsimp only [G]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq] at hh
  calc
    _ ≤ B * |x - center| := hh
    _ = _ := by
      dsimp only [B, q, CurieWeiss.finiteQ]
      rw [← sq_abs (x - center)]
      ring

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
