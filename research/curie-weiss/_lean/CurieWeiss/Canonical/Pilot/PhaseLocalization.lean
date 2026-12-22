module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.Canonical.Pilot.NearestState
public import CurieWeiss.WellDomination
public import CurieWeiss.PhaseSymmetry

open Set Filter MeasureTheory
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- Equation (9), with the canonical well's complete characterization consumed. -/
theorem entropy_phase_localization (p : Parameters) (x : ℝ) (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    (x ^ 2 - s p ^ 2) ^ 2 / 12 ≤
      CurieWeiss.entropyPotential (1 + p.delta) x - CurieWeiss.entropyPotential (1 + p.delta) (s p) ∧
    (p.delta / 6) * (x + s p) ^ 2 ≤
      CurieWeiss.entropyPotential (1 + p.delta) x - CurieWeiss.entropyPotential (1 + p.delta) (s p) := by
  have hs := well_characterization p.delta p.delta_pos p.delta_le
  constructor
  · simpa only [CurieWeiss.entropyPotential_even] using
      CurieWeiss.entropy_phase_quartic_negative p.delta (s p) x hs.1.1 hs.1.2 ⟨hx0, hx1⟩
  · simpa only [CurieWeiss.entropyPotential_even] using
      CurieWeiss.entropy_phase_gaussian_negative p.delta (s p) x p.delta_pos p.delta_le hs.1.1 hs.1.2 ⟨hx0, hx1⟩

/-- Exact endpoint-inclusive entropy envelope, before any diffusion comparison. -/
theorem entropy_well_envelope (p : Parameters) (x : ℝ) (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    Real.exp (-((p.N : ℝ) *
      (CurieWeiss.entropyPotential (1 + p.delta) x - CurieWeiss.entropyPotential (1 + p.delta) (s p)))) ≤
      Real.exp (-((p.N : ℝ) * p.delta / 6) * (x + s p) ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (entropy_phase_localization p x hx0 hx1).2
    (Nat.cast_nonneg p.N : (0 : ℝ) ≤ p.N)
  apply Real.exp_le_exp.mpr
  nlinarith only [h]

/-- The reflecting endpoint has a fixed entropy gap. -/
theorem entropy_remote_gap (p : Parameters) (x : ℝ) (hx0 : -1 ≤ x) (hx1 : x ≤ -1 / 2) :
    (1 / 300 : ℝ) ≤
      CurieWeiss.entropyPotential (1 + p.delta) x - CurieWeiss.entropyPotential (1 + p.delta) (s p) := by
  have hs := well_characterization p.delta p.delta_pos p.delta_le
  simpa only [CurieWeiss.entropyPotential_even] using
    CurieWeiss.negative_endpoint_entropy_gap p.delta (s p) x p.delta_pos p.delta_le
      hs.1.1 hs.1.2 ⟨hx0, hx1⟩

/-- The finite-size potential slope at the entropy well is exactly q*s. -/
theorem exact_slope_at_entropy_well (p : Parameters) :
    -CurieWeiss.exactDrift p.N (1 + p.delta) (s p) /
      CurieWeiss.exactAmplitude p.N (1 + p.delta) (s p) = q p * s p := by
  have hs := well_characterization p.delta p.delta_pos p.delta_le
  have hsmem : s p ∈ Ioo (0 : ℝ) 1 := hs.1.1
  have hsroot : Real.artanh (s p) = (1 + p.delta) * s p := hs.1.2
  have ht : CurieWeiss.localTanh (1 + p.delta) (s p) = s p := by
    unfold CurieWeiss.localTanh
    rw [← hsroot, Real.tanh_artanh (show s p ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith only [hsmem.1], hsmem.2⟩)]
  have hz : CurieWeiss.reducedSlope (1 + p.delta) (s p) = 0 := by
    simp only [CurieWeiss.reducedSlope, ht, sub_self, zero_div]
  rw [CurieWeiss.exact_potential_slope_mobius p.N (1 + p.delta) (s p) p.N_pos
    (by linarith only [hsmem.1]) hsmem.2.le, hz, ht]
  simp only [zero_add, mul_zero, add_zero, div_one, q, CurieWeiss.finiteQ]

private def finiteGDerivative (p : Parameters) (x : ℝ) : ℝ :=
  (1 + p.delta) * (1 - q p) *
    (1 - CurieWeiss.localTanh (1 + p.delta) x ^ 2) *
    (1 + q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2) /
    (1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2) ^ 2

private def finiteGSecondDerivative (p : Parameters) (x : ℝ) : ℝ :=
  -2 * (1 + p.delta) ^ 2 * CurieWeiss.localTanh (1 + p.delta) x * (1 - q p) *
    (1 - CurieWeiss.localTanh (1 + p.delta) x ^ 2) *
    (1 - 3 * q p + q p * (3 - q p) * CurieWeiss.localTanh (1 + p.delta) x ^ 2) /
    (1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2) ^ 3

private theorem hasDerivAt_finiteG (p : Parameters) (x : ℝ) :
    HasDerivAt (CurieWeiss.effectiveTanh p.N (1 + p.delta)) (finiteGDerivative p x) x := by
  have hd : HasDerivAt (CurieWeiss.localTanh (1 + p.delta))
      ((1 + p.delta) * (1 - CurieWeiss.localTanh (1 + p.delta) x ^ 2)) x := by
    convert (CurieWeiss.hasDerivAt_tanh_exact ((1 + p.delta) * x)).comp x
      ((hasDerivAt_id x).const_mul (1 + p.delta)) using 1 <;>
      first | rfl | (unfold CurieWeiss.localTanh; ring)
  have hp := (CurieWeiss.finite_factor_denominators_pos p.N (1 + p.delta) x).1
  change 0 < 1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2 at hp
  convert (hd.const_mul (1 - q p)).div
    (((hd.pow 2).const_mul (q p)).const_sub 1) hp.ne' using 1
  · funext y
    rfl
  · unfold finiteGDerivative
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hp.ne']
    ring

private theorem hasDerivAt_finiteGDerivative (p : Parameters) (x : ℝ) :
    HasDerivAt (finiteGDerivative p) (finiteGSecondDerivative p x) x := by
  have hd : HasDerivAt (CurieWeiss.localTanh (1 + p.delta))
      ((1 + p.delta) * (1 - CurieWeiss.localTanh (1 + p.delta) x ^ 2)) x := by
    convert (CurieWeiss.hasDerivAt_tanh_exact ((1 + p.delta) * x)).comp x
      ((hasDerivAt_id x).const_mul (1 + p.delta)) using 1 <;>
      first | rfl | (unfold CurieWeiss.localTanh; ring)
  have hp := (CurieWeiss.finite_factor_denominators_pos p.N (1 + p.delta) x).1
  change 0 < 1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2 at hp
  have hd2 := hd.pow 2
  have hn := (((hd2.const_sub 1).const_mul ((1 + p.delta) * (1 - q p))).mul
    ((hd2.const_mul (q p)).const_add 1))
  have hden := (((hd2.const_mul (q p)).const_sub 1).pow 2)
  convert hn.div hden (pow_ne_zero 2 hp.ne') using 1
  · funext y
    rfl
  · unfold finiteGSecondDerivative
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hp.ne']
    ring

private def finiteCurvatureBase : ℝ := 1 - Real.tanh (101 / 100 : ℝ) ^ 2

private theorem finiteCurvatureBase_pos : 0 < finiteCurvatureBase := by
  unfold finiteCurvatureBase
  exact sub_pos.mpr (Real.tanh_sq_lt_one _)

private theorem finiteCurvatureBase_le_one : finiteCurvatureBase ≤ 1 := by
  unfold finiteCurvatureBase
  linarith only [sq_nonneg (Real.tanh (101 / 100 : ℝ))]

private theorem tanh_monotone_for_localization : Monotone Real.tanh := by
  exact monotone_of_hasDerivAt_nonneg CurieWeiss.hasDerivAt_tanh_exact
    (fun x => (sub_pos.mpr (Real.tanh_sq_lt_one x)).le)

private theorem localTanh_deriv (p : Parameters) (x : ℝ) :
    HasDerivAt (CurieWeiss.localTanh (1 + p.delta))
      ((1 + p.delta) * (1 - CurieWeiss.localTanh (1 + p.delta) x ^ 2)) x := by
  convert (CurieWeiss.hasDerivAt_tanh_exact ((1 + p.delta) * x)).comp x
    ((hasDerivAt_id x).const_mul (1 + p.delta)) using 1 <;>
    first | rfl | (unfold CurieWeiss.localTanh; ring)

private theorem localTanh_uniform_bounds (p : Parameters) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ CurieWeiss.localTanh (1 + p.delta) x ∧
      CurieWeiss.localTanh (1 + p.delta) x ≤ 2 * x ∧
      finiteCurvatureBase ≤ 1 - CurieWeiss.localTanh (1 + p.delta) x ^ 2 := by
  have hb : 0 ≤ 1 + p.delta := by linarith only [p.delta_pos]
  have harg : 0 ≤ (1 + p.delta) * x := mul_nonneg hb hx.1
  have ht0 : 0 ≤ CurieWeiss.localTanh (1 + p.delta) x :=
    CurieWeiss.tanh_nonneg_of_nonneg _ harg
  have htβ : CurieWeiss.localTanh (1 + p.delta) x ≤ Real.tanh (101 / 100 : ℝ) := by
    apply tanh_monotone_for_localization
    exact (mul_le_mul_of_nonneg_left hx.2 hb).trans (by linarith only [p.delta_le])
  have hu := CurieWeiss.tanh_le_self ((1 + p.delta) * x) harg
  have hu2 : (1 + p.delta) * x ≤ 2 * x :=
    mul_le_mul_of_nonneg_right (by linarith only [p.delta_le]) hx.1
  refine ⟨ht0, hu.trans hu2, ?_⟩
  have hsq := pow_le_pow_left₀ ht0 htβ 2
  unfold finiteCurvatureBase
  linarith only [hsq]

private theorem localTanh_uniform_lower (p : Parameters) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    finiteCurvatureBase * x ≤ CurieWeiss.localTanh (1 + p.delta) x := by
  let f : ℝ → ℝ := fun y => CurieWeiss.localTanh (1 + p.delta) y - finiteCurvatureBase * y
  have hd (y : ℝ) : HasDerivAt f
      ((1 + p.delta) * (1 - CurieWeiss.localTanh (1 + p.delta) y ^ 2) - finiteCurvatureBase) y := by
    convert (localTanh_deriv p y).sub ((hasDerivAt_id y).const_mul finiteCurvatureBase) using 1 <;>
      first | rfl | ring
  have hm : MonotoneOn f (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := interior_subset hy
    have h := (localTanh_uniform_bounds p y hy').2.2
    rw [(hd y).deriv]
    have hp := mul_nonneg p.delta_pos.le
      (sub_pos.mpr (Real.tanh_sq_lt_one ((1 + p.delta) * y))).le
    change 0 ≤ p.delta * (1 - CurieWeiss.localTanh (1 + p.delta) y ^ 2) at hp
    nlinarith only [h, hp]
  have h := hm ⟨le_rfl, by norm_num⟩ hx hx.1
  simpa only [f, CurieWeiss.localTanh, mul_zero, Real.tanh_zero, sub_self,
    sub_nonneg] using h

private theorem local_q_bounds (p : Parameters) (hK : 1 ≤ K p) :
    0 ≤ q p ∧ q p ≤ (1 + p.delta) * p.delta ^ 2 ∧ q p < 1 / 1000 := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hb : 0 ≤ 1 + p.delta := by linarith only [p.delta_pos]
  have hu : 0 ≤ (1 + p.delta) / (p.N : ℝ) := div_nonneg hb hn.le
  have hinv : 1 / (p.N : ℝ) ≤ p.delta ^ 2 :=
    (div_le_iff₀ hn).2 (by simpa only [K, mul_comm] using hK)
  have hq0 : 0 ≤ q p := CurieWeiss.tanh_nonneg_of_nonneg _ hu
  have hqu : q p ≤ (1 + p.delta) * p.delta ^ 2 := by
    calc
      _ ≤ (1 + p.delta) / (p.N : ℝ) := CurieWeiss.tanh_le_self _ hu
      _ = (1 + p.delta) * (1 / (p.N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hb
  have hd2 : p.delta ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ p.delta_pos.le p.delta_le 2
  have hprod := mul_le_mul_of_nonneg_left hd2 hb
  exact ⟨hq0, hqu, by nlinarith only [hqu, hprod, p.delta_le]⟩

/-- Uniform finite-N curvature; constants here are coarser than the printed (10). -/
private theorem finiteG_curvature_bounds (p : Parameters) (hK : 1 ≤ K p)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    finiteCurvatureBase ^ 2 * x ≤ -finiteGSecondDerivative p x ∧
      -finiteGSecondDerivative p x ≤ 256 * x := by
  let t := CurieWeiss.localTanh (1 + p.delta) x
  let d := 1 - q p * t ^ 2
  let P := 1 - 3 * q p + q p * (3 - q p) * t ^ 2
  have hx0 : 0 ≤ x := hx.1
  have hq := local_q_bounds p hK
  have ht := localTanh_uniform_bounds p x hx
  have hl := localTanh_uniform_lower p x hx
  have ht2 : t ^ 2 < 1 := Real.tanh_sq_lt_one _
  have ht0 : 0 ≤ t := ht.1
  have hd : (1 / 2 : ℝ) ≤ d ∧ d ≤ 1 := by
    dsimp only [d]
    have hqt : q p * t ^ 2 ≤ q p := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2.le hq.1
    constructor
    · linarith only [hqt, hq.2.2]
    · exact sub_le_self _ (mul_nonneg hq.1 (sq_nonneg _))
  have hP : (99 / 100 : ℝ) ≤ P ∧ P ≤ 2 := by
    have hq3 : 0 ≤ 3 - q p := by linarith only [hq.2.2]
    have hprod0 := mul_nonneg (mul_nonneg hq.1 hq3) (sq_nonneg t)
    have hprod1 := mul_le_mul_of_nonneg_left ht2.le (mul_nonneg hq.1 hq3)
    dsimp only [P]
    constructor <;> nlinarith only [hq.1, hq.2.2, hprod0, hprod1]
  have hb : 1 ≤ 1 + p.delta ∧ 1 + p.delta ≤ 2 := by constructor <;> linarith only [p.delta_pos, p.delta_le]
  have hb2 : 1 ≤ (1 + p.delta) ^ 2 ∧ (1 + p.delta) ^ 2 ≤ 4 := by
    constructor
    · simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hb.1 2
    · simpa only [show (2 : ℝ) ^ 2 = 4 from by norm_num] using
        pow_le_pow_left₀ (by linarith only [hb.1] : 0 ≤ 1 + p.delta) hb.2 2
  have hfactor : 1 ≤ 2 * (1 + p.delta) ^ 2 * (1 - q p) * P := by
    have h1 : (99 / 100 : ℝ) ≤ 1 - q p := by linarith only [hq.2.2]
    have hm := mul_le_mul hb2.1 h1 (by norm_num : (0 : ℝ) ≤ 99 / 100) (by positivity : 0 ≤ (1 + p.delta) ^ 2)
    have hm2 := mul_le_mul_of_nonneg_right hm (by linarith only [hP.1] : 0 ≤ P)
    nlinarith only [hm2, hP.1]
  have htl : finiteCurvatureBase ^ 2 * x ≤ t * (1 - t ^ 2) := by
    have h := mul_le_mul hl ht.2.2 finiteCurvatureBase_pos.le ht0
    nlinarith only [h]
  have hn0 : 0 ≤ t * (1 - t ^ 2) := mul_nonneg ht0 (sub_pos.mpr ht2).le
  have hnumlo : finiteCurvatureBase ^ 2 * x ≤
      2 * (1 + p.delta) ^ 2 * t * (1 - q p) * (1 - t ^ 2) * P := by
    have hm := mul_le_mul_of_nonneg_right hfactor hn0
    nlinarith only [hm, htl]
  have hnumhi : 2 * (1 + p.delta) ^ 2 * t * (1 - q p) * (1 - t ^ 2) * P ≤ 32 * x := by
    have h1q : 0 ≤ 1 - q p ∧ 1 - q p ≤ 1 := by constructor <;> linarith only [hq.1, hq.2.2]
    have h1t : 0 ≤ 1 - t ^ 2 ∧ 1 - t ^ 2 ≤ 1 := ⟨(sub_pos.mpr ht2).le, sub_le_self _ (sq_nonneg _)⟩
    have hP0 : 0 ≤ P := by linarith only [hP.1]
    have h1q0 : 0 ≤ 1 - q p := h1q.1
    have h1t0 : 0 ≤ 1 - t ^ 2 := h1t.1
    calc
      _ ≤ 2 * 4 * (2 * x) * 1 * 1 * 2 := by
        gcongr <;> first | assumption | exact hb2.2 | exact ht.2.1 | exact h1q.2 | exact h1t.2 | exact hP.2
      _ = 32 * x := by ring
  have hd3lo : (1 / 8 : ℝ) ≤ d ^ 3 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd.1 3 using 1 <;> norm_num
  have hd3hi : d ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by linarith only [hd.1] : 0 ≤ d) hd.2 3
  have hdpos : 0 < d ^ 3 := pow_pos (lt_of_lt_of_le (by norm_num) hd.1) 3
  have heq : -finiteGSecondDerivative p x =
      (2 * (1 + p.delta) ^ 2 * t * (1 - q p) * (1 - t ^ 2) * P) / d ^ 3 := by
    unfold finiteGSecondDerivative
    dsimp only [t, P, d]
    ring
  rw [heq]
  constructor
  · apply (le_div_iff₀ hdpos).2
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hx.1) hd3hi).trans hnumlo
  · apply (div_le_iff₀ hdpos).2
    have hm := mul_le_mul_of_nonneg_left hd3lo (by positivity : 0 ≤ 256 * x)
    nlinarith only [hnumhi, hm]

private theorem finiteG_zero (p : Parameters) : CurieWeiss.effectiveTanh p.N (1 + p.delta) 0 = 0 := by
  simp only [CurieWeiss.effectiveTanh, CurieWeiss.localTanh, mul_zero, Real.tanh_zero,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_div]

private theorem finiteG_ratio_numerator (p : Parameters) (hK : 1 ≤ K p)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    -(256 / 3 : ℝ) * x ^ 3 ≤
      x * finiteGDerivative p x - CurieWeiss.effectiveTanh p.N (1 + p.delta) x ∧
    x * finiteGDerivative p x - CurieWeiss.effectiveTanh p.N (1 + p.delta) x ≤
      -(finiteCurvatureBase ^ 2 / 3) * x ^ 3 := by
  let H : ℝ → ℝ := fun y => y * finiteGDerivative p y - CurieWeiss.effectiveTanh p.N (1 + p.delta) y
  have hdH (y : ℝ) : HasDerivAt H (y * finiteGSecondDerivative p y) y := by
    convert ((hasDerivAt_id y).mul (hasDerivAt_finiteGDerivative p y)).sub (hasDerivAt_finiteG p y) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have h0 : H 0 = 0 := by simp only [H, zero_mul, finiteG_zero, sub_self]
  have hlowD (y : ℝ) : HasDerivAt (fun z => H z + (256 / 3 : ℝ) * z ^ 3)
      (y * finiteGSecondDerivative p y + 256 * y ^ 2) y := by
    convert (hdH y).add (((hasDerivAt_id y).pow 3).const_mul (256 / 3 : ℝ)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have huppD (y : ℝ) : HasDerivAt (fun z => H z + (finiteCurvatureBase ^ 2 / 3) * z ^ 3)
      (y * finiteGSecondDerivative p y + finiteCurvatureBase ^ 2 * y ^ 2) y := by
    convert (hdH y).add (((hasDerivAt_id y).pow 3).const_mul (finiteCurvatureBase ^ 2 / 3)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hmlo : MonotoneOn (fun z => H z + (256 / 3 : ℝ) * z ^ 3) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y _ => (hlowD y).continuousAt.continuousWithinAt)
      (fun y _ => (hlowD y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := interior_subset hy
    have hh := mul_le_mul_of_nonneg_left (finiteG_curvature_bounds p hK y hy').2 hy'.1
    rw [(hlowD y).deriv]
    nlinarith only [hh]
  have hmhi : AntitoneOn (fun z => H z + (finiteCurvatureBase ^ 2 / 3) * z ^ 3) (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun y _ => (huppD y).continuousAt.continuousWithinAt)
      (fun y _ => (huppD y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := interior_subset hy
    have hh := mul_le_mul_of_nonneg_left (finiteG_curvature_bounds p hK y hy').1 hy'.1
    rw [(huppD y).deriv]
    nlinarith only [hh]
  have h1 := hmlo ⟨le_rfl, by norm_num⟩ hx hx.1
  have h2 := hmhi ⟨le_rfl, by norm_num⟩ hx hx.1
  change H 0 + (256 / 3 : ℝ) * 0 ^ 3 ≤ H x + (256 / 3 : ℝ) * x ^ 3 at h1
  change H x + (finiteCurvatureBase ^ 2 / 3) * x ^ 3 ≤ H 0 + (finiteCurvatureBase ^ 2 / 3) * 0 ^ 3 at h2
  rw [h0, zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero] at h1 h2
  exact ⟨by dsimp only [H] at h1; linarith only [h1], by dsimp only [H] at h2; linarith only [h2]⟩

private theorem finiteG_ratio_drop (p : Parameters) (hK : 1 ≤ K p)
    (x y : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) (hxy : x ≤ y) :
    (finiteCurvatureBase ^ 2 / 6) * (y ^ 2 - x ^ 2) ≤
      CurieWeiss.effectiveTanh p.N (1 + p.delta) x / x -
        CurieWeiss.effectiveTanh p.N (1 + p.delta) y / y ∧
    CurieWeiss.effectiveTanh p.N (1 + p.delta) x / x -
        CurieWeiss.effectiveTanh p.N (1 + p.delta) y / y ≤
      (256 / 6 : ℝ) * (y ^ 2 - x ^ 2) := by
  let R : ℝ → ℝ := fun z => CurieWeiss.effectiveTanh p.N (1 + p.delta) z / z
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt R
      ((z * finiteGDerivative p z - CurieWeiss.effectiveTanh p.N (1 + p.delta) z) / z ^ 2) z := by
    convert (hasDerivAt_finiteG p z).div (hasDerivAt_id z) hz.ne' using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hdlo (z : ℝ) (hz : 0 < z) : HasDerivAt
      (fun v => R v + (finiteCurvatureBase ^ 2 / 6) * v ^ 2)
      ((z * finiteGDerivative p z - CurieWeiss.effectiveTanh p.N (1 + p.delta) z) / z ^ 2 +
        (finiteCurvatureBase ^ 2 / 3) * z) z := by
    convert (hd z hz).add (((hasDerivAt_id z).pow 2).const_mul (finiteCurvatureBase ^ 2 / 6)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hdhi (z : ℝ) (hz : 0 < z) : HasDerivAt
      (fun v => R v + (256 / 6 : ℝ) * v ^ 2)
      ((z * finiteGDerivative p z - CurieWeiss.effectiveTanh p.N (1 + p.delta) z) / z ^ 2 +
        (256 / 3 : ℝ) * z) z := by
    convert (hd z hz).add (((hasDerivAt_id z).pow 2).const_mul (256 / 6 : ℝ)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hmlo : AntitoneOn (fun v => R v + (finiteCurvatureBase ^ 2 / 6) * v ^ 2) (Ioc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun z hz => (hdlo z hz.1).continuousAt.continuousWithinAt)
      (fun z hz => (hdlo z (interior_subset hz).1).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : z ∈ Ioc (0 : ℝ) 1 := interior_subset hz
    have hb := (finiteG_ratio_numerator p hK z ⟨hz'.1.le, hz'.2⟩).2
    rw [(hdlo z hz'.1).deriv]
    have hb' : (z * finiteGDerivative p z - CurieWeiss.effectiveTanh p.N (1 + p.delta) z) / z ^ 2 ≤
        -(finiteCurvatureBase ^ 2 / 3) * z := by
      apply (div_le_iff₀ (sq_pos_of_pos hz'.1)).2
      nlinarith only [hb]
    linarith only [hb']
  have hmhi : MonotoneOn (fun v => R v + (256 / 6 : ℝ) * v ^ 2) (Ioc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun z hz => (hdhi z hz.1).continuousAt.continuousWithinAt)
      (fun z hz => (hdhi z (interior_subset hz).1).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : z ∈ Ioc (0 : ℝ) 1 := interior_subset hz
    have hb := (finiteG_ratio_numerator p hK z ⟨hz'.1.le, hz'.2⟩).1
    rw [(hdhi z hz'.1).deriv]
    have hb' : -(256 / 3 : ℝ) * z ≤
        (z * finiteGDerivative p z - CurieWeiss.effectiveTanh p.N (1 + p.delta) z) / z ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hz'.1)).2
      nlinarith only [hb]
    linarith only [hb']
  have h1 := hmlo hx hy hxy
  have h2 := hmhi hx hy hxy
  dsimp only [R] at h1 h2
  constructor <;> linarith only [h1, h2]

private theorem finiteG_nonneg_le_tanh (p : Parameters) (hK : 1 ≤ K p)
    (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ CurieWeiss.effectiveTanh p.N (1 + p.delta) x ∧
      CurieWeiss.effectiveTanh p.N (1 + p.delta) x ≤ CurieWeiss.localTanh (1 + p.delta) x := by
  have hq := local_q_bounds p hK
  have ht0 : 0 ≤ CurieWeiss.localTanh (1 + p.delta) x :=
    CurieWeiss.tanh_nonneg_of_nonneg _ (mul_nonneg (by linarith only [p.delta_pos]) hx)
  have ht2 : CurieWeiss.localTanh (1 + p.delta) x ^ 2 < 1 := Real.tanh_sq_lt_one _
  have hd := (CurieWeiss.finite_factor_denominators_pos p.N (1 + p.delta) x).1
  change 0 < 1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2 at hd
  change 0 ≤ (1 - q p) * CurieWeiss.localTanh (1 + p.delta) x /
    (1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2) ∧ _
  constructor
  · exact div_nonneg (mul_nonneg (by linarith only [hq.2.2]) ht0) hd.le
  · unfold CurieWeiss.effectiveTanh
    change (1 - q p) * CurieWeiss.localTanh (1 + p.delta) x /
      (1 - q p * CurieWeiss.localTanh (1 + p.delta) x ^ 2) ≤ _
    apply (div_le_iff₀ hd).2
    have hm := mul_nonneg (mul_nonneg hq.1 ht0) (sub_pos.mpr ht2).le
    nlinarith only [hm]

private theorem finiteG_above_half_sqrt (p : Parameters) (hK : 1 ≤ K p) :
    Real.sqrt p.delta / 2 <
      CurieWeiss.effectiveTanh p.N (1 + p.delta) (Real.sqrt p.delta / 2) := by
  let a := Real.sqrt p.delta / 2
  let t := CurieWeiss.localTanh (1 + p.delta) a
  have ha : 0 < a := div_pos (Real.sqrt_pos_of_pos p.delta_pos) (by norm_num)
  have ha2 : a ^ 2 = p.delta / 4 := by dsimp only [a]; rw [div_pow, Real.sq_sqrt p.delta_pos.le]; norm_num
  have ha3 : a ^ 3 = p.delta * a / 4 := by
    calc
      a ^ 3 = a ^ 2 * a := by ring
      _ = (p.delta / 4) * a := by rw [ha2]
      _ = p.delta * a / 4 := by ring
  have hb : 0 ≤ 1 + p.delta := by linarith only [p.delta_pos]
  have hb2 : 1 + p.delta ≤ 2 := by linarith only [p.delta_le]
  have hb3 : (1 + p.delta) ^ 3 ≤ 3 := by
    have h := pow_le_pow_left₀ hb (by linarith only [p.delta_le] : 1 + p.delta ≤ 4 / 3) 3
    norm_num at h
    linarith only [h]
  have harg : 0 ≤ (1 + p.delta) * a := mul_nonneg hb ha.le
  have htlow : a + (3 / 4 : ℝ) * p.delta * a ≤ t := by
    have h := CurieWeiss.sub_tanh_le_cubic ((1 + p.delta) * a) harg
    have hp := mul_le_mul_of_nonneg_right hb3 (pow_nonneg ha.le 3)
    rw [mul_pow] at h
    dsimp only [t, CurieWeiss.localTanh] at *
    nlinarith only [h, hp, ha3]
  have hthi : t ≤ 2 * a :=
    (CurieWeiss.tanh_le_self _ harg).trans (mul_le_mul_of_nonneg_right hb2 ha.le)
  have ht0 : 0 ≤ t := CurieWeiss.tanh_nonneg_of_nonneg _ harg
  have hq := local_q_bounds p hK
  have hqsmall : q p ≤ p.delta / 50 := by
    have hm := mul_le_mul_of_nonneg_right hb2 (sq_nonneg p.delta)
    have hm2 := mul_le_mul_of_nonneg_left p.delta_le p.delta_pos.le
    nlinarith only [hq.2.1, hm, hm2]
  have hqt : q p * t ≤ p.delta * a / 25 := by
    have h := mul_le_mul hqsmall hthi ht0 (div_nonneg p.delta_pos.le (by norm_num) : 0 ≤ p.delta / 50)
    nlinarith only [h]
  have hden := (CurieWeiss.finite_factor_denominators_pos p.N (1 + p.delta) a).1
  change 0 < 1 - q p * t ^ 2 at hden
  have hdenle : 1 - q p * t ^ 2 ≤ 1 := sub_le_self _ (mul_nonneg hq.1 (sq_nonneg _))
  have hnum0 : 0 ≤ (1 - q p) * t := mul_nonneg (by linarith only [hq.2.2]) ht0
  have hg : (1 - q p) * t ≤ CurieWeiss.effectiveTanh p.N (1 + p.delta) a := by
    change (1 - q p) * t ≤ (1 - q p) * t / (1 - q p * t ^ 2)
    exact (le_div_iff₀ hden).2 (mul_le_of_le_one_right hnum0 hdenle)
  have hpa : 0 < p.delta * a := mul_pos p.delta_pos ha
  change a < _
  nlinarith only [hg, htlow, hqt, hpa]

/-- Genuine finite-N positive-well existence, before making any choice of well. -/
theorem finite_well_exists (p : Parameters) (hK : 1 ≤ K p) :
    ∃ r : ℝ, Real.sqrt p.delta / 2 ≤ r ∧ r ≤ s p ∧ 0 < r ∧ r < 1 ∧
      CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r := by
  let a := Real.sqrt p.delta / 2
  have ha : 0 < a := div_pos (Real.sqrt_pos_of_pos p.delta_pos) (by norm_num)
  have ha2 : a ^ 2 = p.delta / 4 := by dsimp only [a]; rw [div_pow, Real.sq_sqrt p.delta_pos.le]; norm_num
  have hs := well_characterization p.delta p.delta_pos p.delta_le
  have hsmem : s p ∈ Ioo (0 : ℝ) 1 := hs.1.1
  have hs2 := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs.1.1 hs.1.2
  have has : a ≤ s p := by nlinarith only [ha, ha2, hs2, hsmem.1, p.delta_pos]
  have hsroot : Real.artanh (s p) = (1 + p.delta) * s p := hs.1.2
  have ht : CurieWeiss.localTanh (1 + p.delta) (s p) = s p := by
    unfold CurieWeiss.localTanh
    rw [← hsroot, Real.tanh_artanh (show s p ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith only [hsmem.1], hsmem.2⟩)]
  let f : ℝ → ℝ := fun x => CurieWeiss.effectiveTanh p.N (1 + p.delta) x - x
  have hc : ContinuousOn f (Icc a (s p)) := by
    intro x _
    exact ((hasDerivAt_finiteG p x).continuousAt.sub continuous_id.continuousAt).continuousWithinAt
  have hfa : 0 ≤ f a := sub_nonneg.mpr (finiteG_above_half_sqrt p hK).le
  have hfs : f (s p) ≤ 0 := by
    dsimp only [f]
    apply sub_nonpos.mpr
    calc
      CurieWeiss.effectiveTanh p.N (1 + p.delta) (s p) ≤
          CurieWeiss.localTanh (1 + p.delta) (s p) := (finiteG_nonneg_le_tanh p hK (s p) hsmem.1.le).2
      _ = s p := ht
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc' has hc ⟨hfs, hfa⟩
  refine ⟨r, hr.1, hr.2, ha.trans_le hr.1, hr.2.trans_lt hsmem.2, ?_⟩
  dsimp only [f] at hroot
  linarith only [hroot]

private theorem finiteG_positive_root_unique (p : Parameters) (hK : 1 ≤ K p)
    (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (hgt : CurieWeiss.effectiveTanh p.N (1 + p.delta) t = t) : r = t := by
  have hratio_r : CurieWeiss.effectiveTanh p.N (1 + p.delta) r / r = 1 := by rw [hgr]; exact div_self hr.1.ne'
  have hratio_t : CurieWeiss.effectiveTanh p.N (1 + p.delta) t / t = 1 := by rw [hgt]; exact div_self ht.1.ne'
  apply le_antisymm
  · by_contra h
    have htr : t < r := lt_of_not_ge h
    have hdrop := (finiteG_ratio_drop p hK t r ⟨ht.1, ht.2.le⟩ ⟨hr.1, hr.2.le⟩ htr.le).1
    rw [hratio_r, hratio_t, sub_self] at hdrop
    have hsq : 0 < r ^ 2 - t ^ 2 := sub_pos.mpr ((sq_lt_sq₀ ht.1.le hr.1.le).2 htr)
    exact (not_le_of_gt (mul_pos (div_pos (sq_pos_of_pos finiteCurvatureBase_pos) (by norm_num)) hsq)) hdrop
  · by_contra h
    have hrt : r < t := lt_of_not_ge h
    have hdrop := (finiteG_ratio_drop p hK r t ⟨hr.1, hr.2.le⟩ ⟨ht.1, ht.2.le⟩ hrt.le).1
    rw [hratio_r, hratio_t, sub_self] at hdrop
    have hsq : 0 < t ^ 2 - r ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hr.1.le ht.1.le).2 hrt)
    exact (not_le_of_gt (mul_pos (div_pos (sq_pos_of_pos finiteCurvatureBase_pos) (by norm_num)) hsq)) hdrop

/-- Unique existence of the zero of the actual finite-size potential slope. -/
theorem finite_well_existsUnique :
    ∃ K0 : ℝ, 1 ≤ K0 ∧ ∀ p : Parameters, K0 ≤ K p →
      ∃! r : ℝ, 0 < r ∧ r < 1 ∧
        -CurieWeiss.exactDrift p.N (1 + p.delta) r /
          CurieWeiss.exactAmplitude p.N (1 + p.delta) r = 0 := by
  refine ⟨1, le_rfl, ?_⟩
  intro p hp
  obtain ⟨r, _, _, hr0, hr1, hgr⟩ := finite_well_exists p hp
  have hiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      -CurieWeiss.exactDrift p.N (1 + p.delta) x /
        CurieWeiss.exactAmplitude p.N (1 + p.delta) x = 0 ↔
      CurieWeiss.effectiveTanh p.N (1 + p.delta) x = x := by
    rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) x p.N_pos (by linarith only [hx.1]) hx.2.le]
    rw [div_eq_zero_iff]
    have hd := CurieWeiss.effective_denominator_pos p.N (1 + p.delta) x p.N_pos (by linarith only [hx.1]) hx.2.le
    simp only [hd.ne', or_false, sub_eq_zero]
    exact eq_comm
  refine ⟨r, ⟨hr0, hr1, (hiff r ⟨hr0, hr1⟩).2 hgr⟩, ?_⟩
  intro t ht
  exact finiteG_positive_root_unique p hp t r ⟨ht.1, ht.2.1⟩ ⟨hr0, hr1⟩
    ((hiff t ⟨ht.1, ht.2.1⟩).1 ht.2.2) hgr

/-- The existing fifth-order tanh estimate suffices for the printed lower curvature scale. -/
private theorem finiteCurvatureBase_sq_lower : (1 / 10 : ℝ) ≤ finiteCurvatureBase ^ 2 := by
  have h := (CurieWeiss.tanh_cubic_remainder_bounds (101 / 100 : ℝ) (by norm_num)).2
  norm_num at h
  have ht : Real.tanh (101 / 100 : ℝ) ≤ 81 / 100 := by linarith only [h]
  have ht0 := CurieWeiss.tanh_nonneg_of_nonneg (101 / 100 : ℝ) (by norm_num)
  have htsq := pow_le_pow_left₀ ht0 ht 2
  have hbase : (3439 / 10000 : ℝ) ≤ finiteCurvatureBase := by
    unfold finiteCurvatureBase
    norm_num at htsq
    linarith only [htsq]
  have hbase2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3439 / 10000) hbase 2
  norm_num at hbase2
  linarith only [hbase2]

/-- Full well location and uniform displacement, with a coarser explicit universal constant. -/
private theorem finite_well_location_and_displacement (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r) :
    Real.sqrt p.delta / 2 ≤ r ∧ r ≤ s p ∧
      s p - r ≤ (24 / finiteCurvatureBase ^ 2) * q p / Real.sqrt p.delta ∧
      finiteCurvatureBase ^ 2 * (s p ^ 2 - r ^ 2) ≤ 6 * q p := by
  obtain ⟨r', hr'low, hr's, hr'0, hr'1, hgr'⟩ := finite_well_exists p hK
  have heq := finiteG_positive_root_unique p hK r' r ⟨hr'0, hr'1⟩ hr hgr' hgr
  subst r'
  have hs := well_characterization p.delta p.delta_pos p.delta_le
  have hsmem : s p ∈ Ioo (0 : ℝ) 1 := hs.1.1
  have hsroot : Real.artanh (s p) = (1 + p.delta) * s p := hs.1.2
  have ht : CurieWeiss.localTanh (1 + p.delta) (s p) = s p := by
    unfold CurieWeiss.localTanh
    rw [← hsroot, Real.tanh_artanh (show s p ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith only [hsmem.1], hsmem.2⟩)]
  have hq := local_q_bounds p hK
  have hden := (CurieWeiss.finite_factor_denominators_pos p.N (1 + p.delta) (s p)).1
  change 0 < 1 - q p * CurieWeiss.localTanh (1 + p.delta) (s p) ^ 2 at hden
  rw [ht] at hden
  have hratio_s : CurieWeiss.effectiveTanh p.N (1 + p.delta) (s p) / s p =
      (1 - q p) / (1 - q p * s p ^ 2) := by
    unfold CurieWeiss.effectiveTanh
    change ((1 - q p) * CurieWeiss.localTanh (1 + p.delta) (s p) /
      (1 - q p * CurieWeiss.localTanh (1 + p.delta) (s p) ^ 2)) / s p = _
    rw [ht]
    field_simp [hden.ne', hsmem.1.ne'] <;> ring
  have hratio_r : CurieWeiss.effectiveTanh p.N (1 + p.delta) r / r = 1 := by rw [hgr]; exact div_self hr.1.ne'
  have hdrop := (finiteG_ratio_drop p hK r (s p) ⟨hr.1, hr.2.le⟩ ⟨hsmem.1, hsmem.2.le⟩ hr's).1
  rw [hratio_r, hratio_s] at hdrop
  have hgap : 1 - (1 - q p) / (1 - q p * s p ^ 2) ≤ q p := by
    have h1q : 0 ≤ 1 - q p := by linarith only [hq.2.2]
    have hdle : 1 - q p * s p ^ 2 ≤ 1 := sub_le_self _ (mul_nonneg hq.1 (sq_nonneg _))
    have hratio : 1 - q p ≤ (1 - q p) / (1 - q p * s p ^ 2) :=
      (le_div_iff₀ hden).2 (mul_le_of_le_one_right h1q hdle)
    linarith only [hratio]
  have hsqgap : finiteCurvatureBase ^ 2 * (s p ^ 2 - r ^ 2) ≤ 6 * q p := by linarith only [hdrop, hgap]
  have hrroot : Real.sqrt p.delta ≤ 2 * r := by linarith only [hr'low]
  have hmul := mul_le_mul_of_nonneg_left hrroot (sub_nonneg.mpr hr's)
  have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg finiteCurvatureBase)
  have hsr : 0 ≤ s p - r := sub_nonneg.mpr hr's
  have hbound : finiteCurvatureBase ^ 2 * (s p - r) * Real.sqrt p.delta ≤ 24 * q p := by
    have hh := mul_nonneg hsr hsr
    nlinarith only [hsqgap, hmul2, mul_nonneg (sq_nonneg finiteCurvatureBase) hh, hq.1]
  refine ⟨hr'low, hr's, ?_, hsqgap⟩
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos p.delta_pos)).2
  calc
    (s p - r) * Real.sqrt p.delta ≤ 24 * q p / finiteCurvatureBase ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos finiteCurvatureBase_pos)).2 (by nlinarith only [hbound])
    _ = (24 / finiteCurvatureBase ^ 2) * q p := by ring

/-- The printed displacement constant in equation (10), for the actual finite-N well. -/
private theorem finite_well_displacement_thirty_six (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r) :
    s p - r ≤ 36 * q p / Real.sqrt p.delta := by
  have hloc := finite_well_location_and_displacement p hK r hr hgr
  have hs := s_mem_Ioo p
  have hroot : Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hsδ := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs hroot
  have hroot2 := Real.sq_sqrt p.delta_pos.le
  have hslo : 5 / 4 * Real.sqrt p.delta ≤ s p := by
    apply (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 5 / 4 * Real.sqrt p.delta) hs.1.le).1
    nlinarith only [hsδ, hroot2, p.delta_pos]
  have hsum : 7 / 4 * Real.sqrt p.delta ≤ s p + r := by linarith only [hslo, hloc.1]
  have hsr : 0 ≤ s p - r := sub_nonneg.mpr hloc.2.1
  have hsq0 : 0 ≤ s p ^ 2 - r ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ hr.1.le hs.1.le).2 hloc.2.1)
  have hm := mul_le_mul_of_nonneg_right finiteCurvatureBase_sq_lower hsq0
  have hsq : s p ^ 2 - r ^ 2 ≤ 60 * q p := by nlinarith only [hm, hloc.2.2.2]
  have hmul := mul_le_mul_of_nonneg_right hsum hsr
  have hq0 := (local_q_bounds p hK).1
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos p.delta_pos)).2
  nlinarith only [hmul, hsq, hq0]

/-- The actual finite-N well with the printed location and displacement bounds in (10). -/
theorem finite_well_exists_with_displacement (p : Parameters) (hK : 1 ≤ K p) :
    ∃ r : ℝ, Real.sqrt p.delta / 2 ≤ r ∧ r ≤ s p ∧ 0 < r ∧ r < 1 ∧
      -CurieWeiss.exactDrift p.N (1 + p.delta) r /
        CurieWeiss.exactAmplitude p.N (1 + p.delta) r = 0 ∧
      0 ≤ s p - r ∧ s p - r ≤ 36 * q p / Real.sqrt p.delta := by
  obtain ⟨r, hrlo, hrs, hr0, hr1, hgr⟩ := finite_well_exists p hK
  refine ⟨r, hrlo, hrs, hr0, hr1, ?_, sub_nonneg.mpr hrs,
    finite_well_displacement_thirty_six p hK r ⟨hr0, hr1⟩ hgr⟩
  rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) r p.N_pos
    (by linarith only [hr0]) hr1.le, hgr, sub_self, zero_div]

private theorem finiteV_continuousOn (p : Parameters) :
    ContinuousOn (CurieWeiss.exactPotential p.N (1 + p.delta)) (Icc (-1 : ℝ) 1) := by
  have hi : IntervalIntegrable
      (fun y => -CurieWeiss.exactDrift p.N (1 + p.delta) y / CurieWeiss.exactAmplitude p.N (1 + p.delta) y)
      volume (-1 : ℝ) 1 :=
    (CurieWeiss.continuousOn_exactPotentialSlope p.N (1 + p.delta) p.N_pos).intervalIntegrable_of_Icc (by norm_num)
  have hzero : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  unfold CurieWeiss.exactPotential
  simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
    (intervalIntegral.continuousOn_primitive_interval' hi hzero)

private theorem finiteV_slope_below_root (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
    -CurieWeiss.exactDrift p.N (1 + p.delta) x / CurieWeiss.exactAmplitude p.N (1 + p.delta) x ≤
      (finiteCurvatureBase ^ 2 / 6) * x * (x ^ 2 - r ^ 2) := by
  have hx1 : x ≤ 1 := hx.2.trans hr.2.le
  rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) x p.N_pos
    (by linarith only [hx.1]) hx1]
  by_cases hx0 : x = 0
  · simpa only [hx0, finiteG_zero, sub_self, zero_mul, mul_zero, zero_div] using (le_rfl : (0 : ℝ) ≤ 0)
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hd := CurieWeiss.effective_denominator_pos p.N (1 + p.delta) x p.N_pos
    (by linarith only [hx.1]) hx1
  have hdle : 1 - x * CurieWeiss.effectiveTanh p.N (1 + p.delta) x ≤ 1 :=
    sub_le_self _ (mul_nonneg hx.1 (finiteG_nonneg_le_tanh p hK x hx.1).1)
  have hdrop := (finiteG_ratio_drop p hK x r ⟨hxp, hx1⟩ ⟨hr.1, hr.2.le⟩ hx.2).1
  rw [hgr, div_self hr.1.ne'] at hdrop
  have hm := mul_le_mul_of_nonneg_left hdrop hx.1
  simp only [mul_sub, mul_div_cancel₀ _ hxp.ne', mul_one] at hm
  have hT : (finiteCurvatureBase ^ 2 / 6) * x * (x ^ 2 - r ^ 2) ≤ 0 := by
    have hsq : x ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hx.1 hr.1.le).2 hx.2
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hx.1) (sub_nonpos.mpr hsq)
  apply (div_le_iff₀ hd).2
  have hdT := mul_le_mul_of_nonpos_left hdle hT
  nlinarith only [hm, hdT]

private theorem finiteV_slope_above_root (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc r 1) :
    (finiteCurvatureBase ^ 2 / 6) * x * (x ^ 2 - r ^ 2) ≤
      -CurieWeiss.exactDrift p.N (1 + p.delta) x / CurieWeiss.exactAmplitude p.N (1 + p.delta) x := by
  have hx0 : 0 < x := hr.1.trans_le hx.1
  rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) x p.N_pos
    (by linarith only [hx0]) hx.2]
  have hd := CurieWeiss.effective_denominator_pos p.N (1 + p.delta) x p.N_pos
    (by linarith only [hx0]) hx.2
  have hdle : 1 - x * CurieWeiss.effectiveTanh p.N (1 + p.delta) x ≤ 1 :=
    sub_le_self _ (mul_nonneg hx0.le (finiteG_nonneg_le_tanh p hK x hx0.le).1)
  have hdrop := (finiteG_ratio_drop p hK r x ⟨hr.1, hr.2.le⟩ ⟨hx0, hx.2⟩ hx.1).1
  rw [hgr, div_self hr.1.ne'] at hdrop
  have hm := mul_le_mul_of_nonneg_left hdrop hx0.le
  simp only [mul_sub, mul_one, mul_div_cancel₀ _ hx0.ne'] at hm
  have hT : 0 ≤ (finiteCurvatureBase ^ 2 / 6) * x * (x ^ 2 - r ^ 2) := by
    have hsq : r ^ 2 ≤ x ^ 2 := (sq_le_sq₀ hr.1.le hx0.le).2 hx.1
    exact mul_nonneg (mul_nonneg (by positivity) hx0.le) (sub_nonneg.mpr hsq)
  apply (le_div_iff₀ hd).2
  exact (mul_le_of_le_one_right hT hdle).trans (by nlinarith only [hm])

/-- The actual finite-N potential has a global quartic well bound, including endpoints. -/
private theorem finiteV_quartic_bound (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (finiteCurvatureBase ^ 2 / 24) * (x ^ 2 - r ^ 2) ^ 2 ≤
      CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) r := by
  let H : ℝ → ℝ := fun y => CurieWeiss.exactPotential p.N (1 + p.delta) y -
    (finiteCurvatureBase ^ 2 / 24) * (y ^ 2 - r ^ 2) ^ 2
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := by
    exact ((finiteV_continuousOn p).mono (fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) => ⟨by linarith only [hy.1], hy.2⟩)).sub
      (by fun_prop)
  have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H
      (-CurieWeiss.exactDrift p.N (1 + p.delta) y / CurieWeiss.exactAmplitude p.N (1 + p.delta) y -
        (finiteCurvatureBase ^ 2 / 6) * y * (y ^ 2 - r ^ 2)) y := by
    convert (CurieWeiss.hasDerivAt_exactPotential p.N (1 + p.delta) y p.N_pos hy).sub
      (((((hasDerivAt_id y).pow 2).sub_const (r ^ 2)).pow 2).const_mul (finiteCurvatureBase ^ 2 / 24)) using 1
    · rfl
    · dsimp only [Pi.pow_apply, id_eq]
      ring
  have hmin : H r ≤ H x := by
    by_cases hxr : x ≤ r
    · have hm : AntitoneOn H (Icc (0 : ℝ) r) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
          (hc.mono (fun y hy => ⟨hy.1, hy.2.trans hr.2.le⟩))
        · intro y hy
          have hy' := interior_subset hy
          exact (hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' := interior_subset hy
          rw [(hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).deriv]
          exact sub_nonpos.mpr (finiteV_slope_below_root p hK r hr hgr y hy')
      exact hm ⟨hx.1, hxr⟩ ⟨hr.1.le, le_rfl⟩ hxr
    · have hrx : r ≤ x := le_of_not_ge hxr
      have hm : MonotoneOn H (Icc r 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc r 1)
          (hc.mono (fun y hy => ⟨hr.1.le.trans hy.1, hy.2⟩))
        · intro y hy
          rw [interior_Icc] at hy
          exact (hd y ⟨by linarith only [hr.1, hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          rw [(hd y ⟨by linarith only [hr.1, hy.1], hy.2⟩).deriv]
          exact sub_nonneg.mpr (finiteV_slope_above_root p hK r hr hgr y ⟨hy.1.le, hy.2.le⟩)
      exact hm ⟨le_rfl, hr.2.le⟩ ⟨hrx, hx.2⟩ hrx
  dsimp only [H] at hmin
  rw [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hmin
  linarith only [hmin]

/-- A coarser universal version of the actual Gaussian well estimate in (10). -/
private theorem finiteV_gaussian_bound (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    (finiteCurvatureBase ^ 2 / 96) * p.delta * (x + r) ^ 2 ≤
      CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) r := by
  have hq := finiteV_quartic_bound p hK r hr hgr (-x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  rw [CurieWeiss.exactPotential_even, neg_sq] at hq
  have hrlo := (finite_well_location_and_displacement p hK r hr hgr).1
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrδ : p.delta / 4 ≤ r ^ 2 := by
    have hsquare := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt p.delta / 2) hrlo 2
    nlinarith only [hsquare, hr2]
  have hxplus : r ^ 2 ≤ (x - r) ^ 2 := by nlinarith only [sq_nonneg x, mul_nonpos_of_nonpos_of_nonneg hx.2 hr.1.le]
  have hm := mul_le_mul_of_nonneg_right (hrδ.trans hxplus) (sq_nonneg (x + r))
  have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ finiteCurvatureBase ^ 2 / 24)
  nlinarith only [hm2, hq]

/-- The actual finite-N potential has a quadratic saddle bound up to its positive well. -/
private theorem finiteV_saddle_bound (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
    CurieWeiss.exactPotential p.N (1 + p.delta) x ≤
      -(finiteCurvatureBase ^ 2 / 96) * p.delta * x ^ 2 := by
  let H : ℝ → ℝ := fun y => CurieWeiss.exactPotential p.N (1 + p.delta) y -
    (finiteCurvatureBase ^ 2 / 6) * (y ^ 4 / 4 - r ^ 2 * y ^ 2 / 2)
  have hc : ContinuousOn H (Icc (0 : ℝ) r) := by
    exact ((finiteV_continuousOn p).mono (fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) r) => ⟨by linarith only [hy.1], hy.2.trans hr.2.le⟩)).sub
      (by fun_prop)
  have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H
      (-CurieWeiss.exactDrift p.N (1 + p.delta) y / CurieWeiss.exactAmplitude p.N (1 + p.delta) y -
        (finiteCurvatureBase ^ 2 / 6) * y * (y ^ 2 - r ^ 2)) y := by
    convert (CurieWeiss.hasDerivAt_exactPotential p.N (1 + p.delta) y p.N_pos hy).sub
      (((((hasDerivAt_id y).pow 4).div_const 4).sub
        ((((hasDerivAt_id y).pow 2).const_mul (r ^ 2)).div_const 2)).const_mul
          (finiteCurvatureBase ^ 2 / 6)) using 1
    · rfl
    · dsimp only [Pi.pow_apply, id_eq]
      norm_num only [Nat.cast_ofNat, Nat.reduceSub]
      ring
  have hm : AntitoneOn H (Icc (0 : ℝ) r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hc
    · intro y hy
      have hy' := interior_subset hy
      exact (hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).deriv]
      exact sub_nonpos.mpr (finiteV_slope_below_root p hK r hr hgr y hy')
  have h := hm ⟨le_rfl, hr.1.le⟩ hx hx.1
  dsimp only [H] at h
  simp only [CurieWeiss.exactPotential_zero, zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, sub_self] at h
  have hrlo := (finite_well_location_and_displacement p hK r hr hgr).1
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrδ : p.delta / 4 ≤ r ^ 2 := by
    have hsquare := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt p.delta / 2) hrlo 2
    nlinarith only [hsquare, hr2]
  have hx2 : x ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hx.1 hr.1.le).2 hx.2
  have hprod := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
  have hprod2 := mul_le_mul_of_nonneg_right hrδ (sq_nonneg x)
  have hprod3 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ finiteCurvatureBase ^ 2)
  have hprod4 := mul_le_mul_of_nonneg_left hprod2 (by positivity : 0 ≤ finiteCurvatureBase ^ 2)
  nlinarith only [h, hprod3, hprod4]

/-- The complete finite-N well construction and phase bounds, including the printed displacement constant 36. -/
theorem finite_well_localization :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧
      ∀ p : Parameters, K0 ≤ K p →
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          (-CurieWeiss.exactDrift p.N (1 + p.delta) r /
            CurieWeiss.exactAmplitude p.N (1 + p.delta) r = 0) ∧
          (∀ t : ℝ, 0 < t → t < 1 →
            -CurieWeiss.exactDrift p.N (1 + p.delta) t /
              CurieWeiss.exactAmplitude p.N (1 + p.delta) t = 0 → t = r) ∧
          Real.sqrt p.delta / 2 ≤ r ∧ r ≤ s p ∧
          s p - r ≤ C * q p / Real.sqrt p.delta ∧
          (∀ x : ℝ, -1 ≤ x → x ≤ 0 →
            c * p.delta * (x + r) ^ 2 ≤
              CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) r) ∧
          (∀ x : ℝ, |x| ≤ r →
            CurieWeiss.exactPotential p.N (1 + p.delta) x ≤ -c * p.delta * x ^ 2) := by
  have hbase := finiteCurvatureBase_pos
  refine ⟨finiteCurvatureBase ^ 2 / 96, by positivity,
    36, by norm_num, 1, le_rfl, ?_⟩
  intro p hp
  obtain ⟨r, hrlo, hrs, hr0, hr1, hgr⟩ := finite_well_exists p hp
  have hrt : -CurieWeiss.exactDrift p.N (1 + p.delta) r /
      CurieWeiss.exactAmplitude p.N (1 + p.delta) r = 0 := by
    rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) r p.N_pos
      (by linarith only [hr0]) hr1.le, hgr, sub_self, zero_div]
  have hdisp := finite_well_displacement_thirty_six p hp r ⟨hr0, hr1⟩ hgr
  refine ⟨r, hr0, hr1, hrt, ?_, hrlo, hrs, hdisp, ?_, ?_⟩
  · intro z hz0 hz1 hzroot
    have hzG : CurieWeiss.effectiveTanh p.N (1 + p.delta) z = z := by
      rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) z p.N_pos
        (by linarith only [hz0]) hz1.le] at hzroot
      have hd := CurieWeiss.effective_denominator_pos p.N (1 + p.delta) z p.N_pos
        (by linarith only [hz0]) hz1.le
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hzroot).resolve_right hd.ne')).symm
    exact finiteG_positive_root_unique p hp z r ⟨hz0, hz1⟩ ⟨hr0, hr1⟩ hzG hgr
  · intro x hx0 hx1
    exact finiteV_gaussian_bound p hp r ⟨hr0, hr1⟩ hgr x ⟨hx0, hx1⟩
  · intro x hx
    by_cases hx0 : 0 ≤ x
    · exact finiteV_saddle_bound p hp r ⟨hr0, hr1⟩ hgr x ⟨hx0, (by simpa only [abs_of_nonneg hx0] using hx)⟩
    · have hxneg : x < 0 := lt_of_not_ge hx0
      have h := finiteV_saddle_bound p hp r ⟨hr0, hr1⟩ hgr (-x)
        ⟨by linarith only [hxneg], by simpa only [abs_of_neg hxneg] using hx⟩
      simpa only [CurieWeiss.exactPotential_even, neg_sq] using h

private theorem finiteDenominatorBase_pos : 0 < (1 - Real.tanh (101 / 100 : ℝ)) :=
  sub_pos.mpr (Real.tanh_lt_one _)

private theorem finiteG_denominator_uniform (p : Parameters) (hK : 1 ≤ K p)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - Real.tanh (101 / 100 : ℝ)) ≤ 1 - x * CurieWeiss.effectiveTanh p.N (1 + p.delta) x := by
  have hg := finiteG_nonneg_le_tanh p hK x hx.1
  have hxt := mul_le_mul_of_nonneg_right hx.2 hg.1
  have ht : CurieWeiss.localTanh (1 + p.delta) x ≤ Real.tanh (101 / 100 : ℝ) := by
    apply tanh_monotone_for_localization
    have hb : 0 ≤ 1 + p.delta := by linarith only [p.delta_pos]
    exact (mul_le_mul_of_nonneg_left hx.2 hb).trans (by linarith only [p.delta_le])
  linarith only [hxt, hg.2, ht]

private theorem finiteV_slope_abs (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |-CurieWeiss.exactDrift p.N (1 + p.delta) x / CurieWeiss.exactAmplitude p.N (1 + p.delta) x| ≤
      (256 / (6 * (1 - Real.tanh (101 / 100 : ℝ)))) * x * |x ^ 2 - r ^ 2| := by
  have hratio_r : CurieWeiss.effectiveTanh p.N (1 + p.delta) r / r = 1 := by rw [hgr]; exact div_self hr.1.ne'
  rw [CurieWeiss.exact_potential_slope p.N (1 + p.delta) x p.N_pos
    (by linarith only [hx.1]) hx.2]
  by_cases hx0 : x = 0
  · simpa only [hx0, finiteG_zero, sub_self, zero_div, abs_zero, mul_zero, zero_mul] using (le_rfl : (0 : ℝ) ≤ 0)
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hnum : |x - CurieWeiss.effectiveTanh p.N (1 + p.delta) x| ≤
      (256 / 6 : ℝ) * x * |x ^ 2 - r ^ 2| := by
    by_cases hxr : x ≤ r
    · have hdrop := finiteG_ratio_drop p hK x r ⟨hxp, hx.2⟩ ⟨hr.1, hr.2.le⟩ hxr
      rw [hratio_r] at hdrop
      have hm1 := mul_le_mul_of_nonneg_left hdrop.1 hx.1
      have hm2 := mul_le_mul_of_nonneg_left hdrop.2 hx.1
      simp only [mul_sub, mul_div_cancel₀ _ hxp.ne', mul_one] at hm1 hm2
      have hsq : x ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hx.1 hr.1.le).2 hxr
      have hnon := mul_nonneg (by positivity : 0 ≤ finiteCurvatureBase ^ 2 / 6) (sub_nonneg.mpr hsq)
      have hnon2 := mul_nonneg hx.1 hnon
      have hn : x - CurieWeiss.effectiveTanh p.N (1 + p.delta) x ≤ 0 := by nlinarith only [hm1, hnon2]
      rw [abs_of_nonpos hn, abs_of_nonpos (sub_nonpos.mpr hsq)]
      nlinarith only [hm2]
    · have hrx : r ≤ x := le_of_not_ge hxr
      have hdrop := finiteG_ratio_drop p hK r x ⟨hr.1, hr.2.le⟩ ⟨hxp, hx.2⟩ hrx
      rw [hratio_r] at hdrop
      have hm1 := mul_le_mul_of_nonneg_left hdrop.1 hx.1
      have hm2 := mul_le_mul_of_nonneg_left hdrop.2 hx.1
      simp only [mul_sub, mul_one, mul_div_cancel₀ _ hxp.ne'] at hm1 hm2
      have hsq : r ^ 2 ≤ x ^ 2 := (sq_le_sq₀ hr.1.le hx.1).2 hrx
      have hnon := mul_nonneg (by positivity : 0 ≤ finiteCurvatureBase ^ 2 / 6) (sub_nonneg.mpr hsq)
      have hnon2 := mul_nonneg hx.1 hnon
      have hn : 0 ≤ x - CurieWeiss.effectiveTanh p.N (1 + p.delta) x := by nlinarith only [hm1, hnon2]
      rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hsq)]
      nlinarith only [hm2]
  have hd := CurieWeiss.effective_denominator_pos p.N (1 + p.delta) x p.N_pos
    (by linarith only [hx.1]) hx.2
  rw [abs_div, abs_of_pos hd]
  calc
    _ ≤ |x - CurieWeiss.effectiveTanh p.N (1 + p.delta) x| / (1 - Real.tanh (101 / 100 : ℝ)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) finiteDenominatorBase_pos
        (finiteG_denominator_uniform p hK x hx)
    _ ≤ ((256 / 6 : ℝ) * x * |x ^ 2 - r ^ 2|) / (1 - Real.tanh (101 / 100 : ℝ)) :=
      div_le_div_of_nonneg_right hnum finiteDenominatorBase_pos.le
    _ = _ := by field_simp [finiteDenominatorBase_pos.ne'] <;> ring

/-- The actual potential also has a uniform upper quartic control about its own well. -/
private theorem finiteV_quartic_upper (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) r ≤
      (256 / (24 * (1 - Real.tanh (101 / 100 : ℝ)))) * (x ^ 2 - r ^ 2) ^ 2 := by
  let D := 256 / (6 * (1 - Real.tanh (101 / 100 : ℝ)))
  let H : ℝ → ℝ := fun y => CurieWeiss.exactPotential p.N (1 + p.delta) y -
    (D / 4) * (y ^ 2 - r ^ 2) ^ 2
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := by
    exact ((finiteV_continuousOn p).mono (fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) => ⟨by linarith only [hy.1], hy.2⟩)).sub (by fun_prop)
  have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H
      (-CurieWeiss.exactDrift p.N (1 + p.delta) y / CurieWeiss.exactAmplitude p.N (1 + p.delta) y -
        D * y * (y ^ 2 - r ^ 2)) y := by
    convert (CurieWeiss.hasDerivAt_exactPotential p.N (1 + p.delta) y p.N_pos hy).sub
      (((((hasDerivAt_id y).pow 2).sub_const (r ^ 2)).pow 2).const_mul (D / 4)) using 1
    · rfl
    · dsimp only [Pi.pow_apply, id_eq]
      ring
  have hmax : H x ≤ H r := by
    by_cases hxr : x ≤ r
    · have hm : MonotoneOn H (Icc (0 : ℝ) r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          (hc.mono (fun y hy => ⟨hy.1, hy.2.trans hr.2.le⟩))
        · intro y hy
          have hy' := interior_subset hy
          exact (hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' := interior_subset hy
          have hsq : y ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hy'.1 hr.1.le).2 hy'.2
          have hh := (abs_le.mp (finiteV_slope_abs p hK r hr hgr y ⟨hy'.1, hy'.2.trans hr.2.le⟩)).1
          rw [abs_of_nonpos (sub_nonpos.mpr hsq)] at hh
          rw [(hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).deriv]
          change 0 ≤ _ - D * y * (y ^ 2 - r ^ 2)
          dsimp only [D]
          nlinarith only [hh]
      exact hm ⟨hx.1, hxr⟩ ⟨hr.1.le, le_rfl⟩ hxr
    · have hrx : r ≤ x := le_of_not_ge hxr
      have hm : AntitoneOn H (Icc r 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc r 1)
          (hc.mono (fun y hy => ⟨hr.1.le.trans hy.1, hy.2⟩))
        · intro y hy
          rw [interior_Icc] at hy
          exact (hd y ⟨by linarith only [hr.1, hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy0 : 0 ≤ y := hr.1.le.trans hy.1.le
          have hsq : r ^ 2 ≤ y ^ 2 := (sq_le_sq₀ hr.1.le hy0).2 hy.1.le
          have hh := (abs_le.mp (finiteV_slope_abs p hK r hr hgr y ⟨hy0, hy.2.le⟩)).2
          rw [abs_of_nonneg (sub_nonneg.mpr hsq)] at hh
          rw [(hd y ⟨by linarith only [hr.1, hy.1], hy.2⟩).deriv]
          dsimp only [D]
          nlinarith only [hh]
      exact hm ⟨le_rfl, hr.2.le⟩ ⟨hrx, hx.2⟩ hrx
  dsimp only [H, D] at hmax
  rw [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hmax
  have hcoeff : 256 / (6 * (1 - Real.tanh (101 / 100 : ℝ))) / 4 =
      256 / (24 * (1 - Real.tanh (101 / 100 : ℝ))) := by
    field_simp [finiteDenominatorBase_pos.ne'] <;> ring
  rw [hcoeff] at hmax
  linarith only [hmax]

private theorem finiteV_centered_at_entropy_well :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters), 1 ≤ K p →
      ∀ x : ℝ, -1 ≤ x → x ≤ 0 →
        (finiteCurvatureBase ^ 2 / 192) * p.delta * (x + s p) ^ 2 - C * q p ^ 2 ≤
          CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) (s p) := by
  let A := finiteCurvatureBase ^ 2 / 96
  let D := 24 / finiteCurvatureBase ^ 2
  let E := 256 / (24 * (1 - Real.tanh (101 / 100 : ℝ)))
  let J := 6 / finiteCurvatureBase ^ 2
  have hbase := finiteCurvatureBase_pos
  have hden := finiteDenominatorBase_pos
  refine ⟨A * D ^ 2 + E * J ^ 2, by dsimp only [A, D, E, J]; positivity, ?_⟩
  intro p hp x hx0 hx1
  have hdelta0 : 0 ≤ p.delta := p.delta_pos.le
  obtain ⟨r, _, _, hr0, hr1, hgr⟩ := finite_well_exists p hp
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hloc := finite_well_location_and_displacement p hp r hr hgr
  have hgauss := finiteV_gaussian_bound p hp r hr hgr x ⟨hx0, hx1⟩
  have hdisp : (s p - r) * Real.sqrt p.delta ≤ D * q p :=
    (le_div_iff₀ (Real.sqrt_pos_of_pos p.delta_pos)).1 hloc.2.2.1
  have hdisp0 : 0 ≤ (s p - r) * Real.sqrt p.delta :=
    mul_nonneg (sub_nonneg.mpr hloc.2.1) (Real.sqrt_nonneg _)
  have hdisp2 := pow_le_pow_left₀ hdisp0 hdisp 2
  have hroot2 := Real.sq_sqrt p.delta_pos.le
  have hdeltasq : p.delta * (s p - r) ^ 2 ≤ D ^ 2 * q p ^ 2 := by
    rw [mul_pow, hroot2, mul_pow] at hdisp2
    nlinarith only [hdisp2]
  have hsqgap0 : 0 ≤ s p ^ 2 - r ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ hr0.le (s_mem_Ioo p).1.le).2 hloc.2.1)
  have hsqgap : s p ^ 2 - r ^ 2 ≤ J * q p := by
    calc
      _ ≤ 6 * q p / finiteCurvatureBase ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hbase)).2 (by nlinarith only [hloc.2.2.2])
      _ = J * q p := by dsimp only [J]; ring
  have hsqgap2 := pow_le_pow_left₀ hsqgap0 hsqgap 2
  have hupper := finiteV_quartic_upper p hp r hr hgr (s p) ⟨(s_mem_Ioo p).1.le, (s_mem_Ioo p).2.le⟩
  have hupper2 := mul_le_mul_of_nonneg_left hsqgap2 (by dsimp only [E]; positivity : 0 ≤ E)
  have hshift : (x + s p) ^ 2 ≤ 2 * (x + r) ^ 2 + 2 * (s p - r) ^ 2 := by
    nlinarith only [sq_nonneg ((x + r) - (s p - r))]
  have hshift2 := mul_le_mul_of_nonneg_left hshift (by dsimp only [A]; positivity : 0 ≤ A * p.delta / 2)
  have hdelta2 := mul_le_mul_of_nonneg_left hdeltasq (by dsimp only [A]; positivity : 0 ≤ A)
  dsimp only [A, E] at hshift2 hdelta2 hupper2
  rw [mul_pow] at hupper2
  dsimp only [A, D, E, J] at *
  nlinarith only [hgauss, hupper, hupper2, hshift2, hdelta2]

private theorem literal_width_sq (p : Parameters) : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
  unfold w
  rw [div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) p.delta_pos.le), one_pow]

/-- Actual U Gaussian domination about the entropy well, including the reflecting endpoint. -/
theorem adjusted_well_gaussian_envelope :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, 1 ≤ K p →
      ∀ x : ℝ, -1 ≤ x → x ≤ 0 →
        Real.exp (-((p.N : ℝ) *
          (CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) x -
            CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) (s p)))) ≤
          C * Real.exp (-c * (x + s p) ^ 2 / w p ^ 2) := by
  obtain ⟨D, hD0, hD⟩ := finiteV_centered_at_entropy_well
  let B := Real.log (Real.cosh (101 / 100 : ℝ))
  have hbase := finiteCurvatureBase_pos
  refine ⟨finiteCurvatureBase ^ 2 / 192, by positivity, Real.exp (D + B), Real.exp_pos _, ?_⟩
  intro p hp x hx0 hx1
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hq := local_q_bounds p hp
  have hqu : q p ≤ 2 / (p.N : ℝ) :=
    (CurieWeiss.tanh_le_self _ (div_nonneg (by linarith only [p.delta_pos]) hn.le)).trans
      (div_le_div_of_nonneg_right (by linarith only [p.delta_le]) hn.le)
  have hnq : (p.N : ℝ) * q p ≤ 2 := by
    have h := (le_div_iff₀ hn).1 hqu
    nlinarith only [h]
  have hnq2 : (p.N : ℝ) * q p ^ 2 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hnq hq.1
    nlinarith only [hm, hq.2.2]
  have hβ : 0 < 1 + p.delta := by linarith only [p.delta_pos]
  have hcosh : Real.cosh ((1 + p.delta) * x) ≤ Real.cosh (101 / 100 : ℝ) := by
    apply Real.cosh_le_cosh.2
    rw [abs_mul, abs_of_pos hβ, abs_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
    have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx0, by linarith only [hx1]⟩
    exact (mul_le_mul_of_nonneg_left hxabs hβ.le).trans (by linarith only [p.delta_le])
  have hlogx : Real.log (Real.cosh ((1 + p.delta) * x)) ≤ B :=
    Real.log_le_log (Real.cosh_pos _) hcosh
  have hlogs : 0 ≤ Real.log (Real.cosh ((1 + p.delta) * s p)) :=
    Real.log_nonneg (Real.one_le_cosh _)
  have hphase := mul_le_mul_of_nonneg_left (hD p hp x hx0 hx1) hn.le
  have herr := mul_le_mul_of_nonneg_left hnq2 hD0.le
  have hw := literal_width_sq p
  have hwidth : 1 / w p ^ 2 = (p.N : ℝ) * p.delta := by
    rw [hw, one_div_one_div]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold CurieWeiss.adjustedPotential
  have hNr := hn.ne'
  have hdenx : (p.N : ℝ) *
      (CurieWeiss.exactPotential p.N (1 + p.delta) x - Real.log (Real.cosh ((1 + p.delta) * x)) / (p.N : ℝ) -
        (CurieWeiss.exactPotential p.N (1 + p.delta) (s p) - Real.log (Real.cosh ((1 + p.delta) * s p)) / (p.N : ℝ))) =
      (p.N : ℝ) * (CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) (s p)) -
        (Real.log (Real.cosh ((1 + p.delta) * x)) - Real.log (Real.cosh ((1 + p.delta) * s p))) := by field_simp [hNr]; ring
  rw [hdenx, div_eq_mul_one_div, hwidth]
  nlinarith only [hphase, herr, hlogx, hlogs]

private theorem entropy_slope_below_well (p : Parameters) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (s p)) :
    CurieWeiss.thermodynamicSlope (1 + p.delta) x ≤ x * (x ^ 2 - s p ^ 2) / 3 := by
  have hs : s p ∈ Ioo (0 : ℝ) 1 := s_mem_Ioo p
  have hroot : Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  by_cases hx0 : x = 0
  · simpa only [hx0, CurieWeiss.thermodynamicSlope, Real.artanh_zero, mul_zero, sub_self, zero_mul, zero_div] using (le_rfl : (0 : ℝ) ≤ 0)
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hm := CurieWeiss.artanh_ratio_cubic_monotone ⟨hxp, hx.2.trans_lt hs.2⟩ hs hx.2
  change Real.artanh x / x - x ^ 2 / 3 ≤ Real.artanh (s p) / s p - s p ^ 2 / 3 at hm
  rw [hroot, mul_div_cancel_right₀ _ hs.1.ne'] at hm
  have hmul := mul_le_mul_of_nonneg_left hm hx.1
  simp only [mul_sub, mul_div_cancel₀ _ hxp.ne'] at hmul
  unfold CurieWeiss.thermodynamicSlope
  nlinarith only [hmul]

/-- Uniform entropy saddle control on its exact well interval. -/
theorem entropy_saddle_bound (p : Parameters) (x : ℝ) (hx : |x| ≤ s p) :
    CurieWeiss.entropyPotential (1 + p.delta) x ≤ -(p.delta / 6) * x ^ 2 := by
  have hs := s_mem_Ioo p
  have hroot : Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hsδ := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs hroot
  have hpos (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (s p)) :
      CurieWeiss.entropyPotential (1 + p.delta) z ≤ -(p.delta / 6) * z ^ 2 := by
    let H : ℝ → ℝ := fun y => CurieWeiss.entropyPotential (1 + p.delta) y - (y ^ 4 / 12 - s p ^ 2 * y ^ 2 / 6)
    have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H
        (CurieWeiss.thermodynamicSlope (1 + p.delta) y - y * (y ^ 2 - s p ^ 2) / 3) y := by
      convert (CurieWeiss.hasDerivAt_entropyPotential (1 + p.delta) y hy).sub
        ((((hasDerivAt_id y).pow 4).div_const 12).sub
          ((((hasDerivAt_id y).pow 2).const_mul (s p ^ 2)).div_const 6)) using 1
      · rfl
      · dsimp only [Pi.pow_apply, id_eq]
        norm_num only [Nat.cast_ofNat, Nat.reduceSub]
        ring
    have hm : AntitoneOn H (Icc (0 : ℝ) (s p)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (s p))
        ((CurieWeiss.continuous_entropyPotential (1 + p.delta)).sub (by fun_prop)).continuousOn
      · intro y hy
        have hy' := interior_subset hy
        exact (hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hs.2⟩).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy' := interior_subset hy
        change deriv H y ≤ 0
        rw [(hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hs.2⟩).deriv]
        exact sub_nonpos.mpr (entropy_slope_below_well p y hy')
    have h := hm ⟨le_rfl, hs.1.le⟩ hz hz.1
    dsimp only [H] at h
    simp only [CurieWeiss.entropyPotential_zero, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, sub_self] at h
    have hz2 : z ^ 2 ≤ s p ^ 2 := (sq_le_sq₀ hz.1 hs.1.le).2 hz.2
    have hm1 := mul_le_mul_of_nonneg_right hz2 (sq_nonneg z)
    have hm2 := mul_le_mul_of_nonneg_right hsδ (sq_nonneg z)
    nlinarith only [h, hm1, hm2]
  by_cases hx0 : 0 ≤ x
  · exact hpos x ⟨hx0, (by simpa only [abs_of_nonneg hx0] using hx)⟩
  · have hxneg : x < 0 := lt_of_not_ge hx0
    have h := hpos (-x) ⟨by linarith only [hxneg], by simpa only [abs_of_neg hxneg] using hx⟩
    simpa only [CurieWeiss.entropyPotential_even, neg_sq] using h

private theorem initial_abs_phase_control (p : Parameters) (hK : 1 ≤ K p) (i : Initial p) :
    |position p i.val| ^ 2 ≤ 2 * s p ^ 2 ∧ |position p i.val| ≤ 1 / 2 ∧
      |position p i.val| - s p ≤ 1 / (p.N : ℝ) := by
  have hs := s_mem_Ioo p
  have hroot : Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hslo := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs hroot
  have hshi := (s_bounds p).2
  have hss : s p ^ 2 ≤ s p := by nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hinv : 1 / (p.N : ℝ) ≤ p.delta ^ 2 :=
    (div_le_iff₀ hn).2 (by simpa only [K, mul_comm] using hK)
  have hd2 := mul_le_mul_of_nonneg_left p.delta_le p.delta_pos.le
  have hinvs : 1 / (p.N : ℝ) ≤ s p / 4 := by nlinarith only [hinv, hd2, hslo, hss, hs.1]
  have hi := (abs_le.mp (initial_rounding p i)).1
  have hineg := initial_position_neg p i hK
  have hit : |position p i.val| ≤ s p + 1 / (p.N : ℝ) := by
    rw [abs_of_neg hineg]
    linarith only [hi]
  have hit2 : |position p i.val| ≤ 5 / 4 * s p := by linarith only [hit, hinvs]
  have hsquare := pow_le_pow_left₀ (abs_nonneg (position p i.val)) hit2 2
  have htwice : |position p i.val| ^ 2 ≤ 2 * s p ^ 2 := by nlinarith only [hsquare, sq_nonneg (s p)]
  have hhalf : |position p i.val| ≤ 1 / 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
    nlinarith only [htwice, hshi, p.delta_le]
  exact ⟨htwice, hhalf, by linarith only [hit]⟩

private theorem entropy_slope_le_one (p : Parameters) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    CurieWeiss.thermodynamicSlope (1 + p.delta) x ≤ 1 := by
  have hx1 : x < 1 := hx.2.trans_lt (by norm_num)
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hx.1 hx.2 2
    norm_num at h
    exact h
  have hd : 0 < 1 - x ^ 2 := by linarith only [hx2]
  have hcross := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hd)).1
    (CurieWeiss.artanh_cubic_upper x hx.1 hx1)
  have hpow := mul_le_mul_of_nonneg_right hx2 hx.1
  have hratio : Real.artanh x - x ≤ x := by
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hd)).1
    have hm := mul_nonneg hx.1 (sub_nonneg.mpr hx2)
    nlinarith only [hcross, hpow, hm, hx.1]
  have hβx : 0 ≤ (1 + p.delta) * x := mul_nonneg (by linarith only [p.delta_pos]) hx.1
  unfold CurieWeiss.thermodynamicSlope
  linarith only [hratio, hx.2, hβx]

/-- The actual entropy saddle envelope reaches every nearest initial state, including ties. -/
theorem entropy_rounded_saddle_envelope (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x : ℝ) (hix : position p i.val ≤ x) (hx0 : x ≤ 0) :
    Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (1 + p.delta) x) ≤
      Real.exp 1 * Real.exp (-(1 / 12 : ℝ) * x ^ 2 / w p ^ 2) := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hi := initial_abs_phase_control p hK i
  have hs := s_mem_Ioo p
  have hxabs : |x| ≤ |position p i.val| := by
    rw [abs_of_nonpos hx0, abs_of_neg (initial_position_neg p i hK)]
    linarith only [hix]
  have hz : 0 ≤ -x := neg_nonneg.mpr hx0
  have hzabs : -x = |x| := (abs_of_nonpos hx0).symm
  have hphase : (p.N : ℝ) * CurieWeiss.entropyPotential (1 + p.delta) (-x) ≤
      -((p.N : ℝ) * p.delta / 12) * (-x) ^ 2 + 1 := by
    by_cases hxs : -x ≤ s p
    · have hF := entropy_saddle_bound p (-x) (by simpa only [abs_of_nonneg hz] using hxs)
      have hm := mul_le_mul_of_nonneg_left hF hn.le
      have hp := mul_nonneg (mul_nonneg hn.le p.delta_pos.le) (sq_nonneg (-x))
      nlinarith only [hm, hp]
    · have hsx : s p ≤ -x := le_of_not_ge hxs
      have hhalf : -x ≤ 1 / 2 := by rw [hzabs]; exact hxabs.trans hi.2.1
      have hc : ContinuousOn (CurieWeiss.entropyPotential (1 + p.delta)) (Icc (s p) (-x)) :=
        (CurieWeiss.continuous_entropyPotential _).continuousOn
      have hd (y : ℝ) (hy : y ∈ interior (Icc (s p) (-x))) :
          HasDerivAt (CurieWeiss.entropyPotential (1 + p.delta))
            (CurieWeiss.thermodynamicSlope (1 + p.delta) y) y := by
        have hy' := interior_subset hy
        exact CurieWeiss.hasDerivAt_entropyPotential _ y ⟨by linarith only [hy'.1, hs.1], by linarith only [hy'.2, hhalf]⟩
      have hbound : ∀ y ∈ interior (Icc (s p) (-x)),
          deriv (CurieWeiss.entropyPotential (1 + p.delta)) y ≤ 1 := by
        intro y hy
        have hy' := interior_subset hy
        rw [(hd y hy).deriv]
        exact entropy_slope_le_one p y ⟨hs.1.le.trans hy'.1, hy'.2.trans hhalf⟩
      have hext := (convex_Icc (s p) (-x)).image_sub_le_mul_sub_of_deriv_le hc
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hbound
        (s p) ⟨le_rfl, hsx⟩ (-x) ⟨hsx, le_rfl⟩ hsx
      have hFs := entropy_saddle_bound p (s p) (by simpa only [abs_of_pos hs.1] using (le_rfl : s p ≤ s p))
      have hxsq : (-x) ^ 2 ≤ 2 * s p ^ 2 := by
        have hm := pow_le_pow_left₀ (abs_nonneg x) hxabs 2
        rw [neg_sq]
        have hm' : x ^ 2 ≤ |position p i.val| ^ 2 := by simpa only [sq_abs] using hm
        exact hm'.trans hi.1
      have hround : -x - s p ≤ 1 / (p.N : ℝ) := by rw [hzabs]; exact (sub_le_sub_right hxabs (s p)).trans hi.2.2
      have hextN := mul_le_mul_of_nonneg_left hext hn.le
      have hroundN := (le_div_iff₀ hn).1 hround
      have hsaddle := mul_le_mul_of_nonneg_left hFs hn.le
      have hsqmul := mul_le_mul_of_nonneg_left hxsq (mul_nonneg hn.le p.delta_pos.le)
      nlinarith only [hextN, hroundN, hsaddle, hsqmul]
  rw [CurieWeiss.entropyPotential_even, neg_sq] at hphase
  have hwidth : 1 / w p ^ 2 = (p.N : ℝ) * p.delta := by rw [literal_width_sq, one_div_one_div]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [div_eq_mul_one_div, hwidth]
  nlinarith only [hphase]

private theorem finiteV_rounded_saddle_phase :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters), 1 ≤ K p →
      ∀ (i : Initial p) (x : ℝ), position p i.val ≤ x → x ≤ 0 →
        (p.N : ℝ) * CurieWeiss.exactPotential p.N (1 + p.delta) x ≤
          -((finiteCurvatureBase ^ 2 / 192) * (p.N : ℝ) * p.delta * x ^ 2) + C := by
  let A := finiteCurvatureBase ^ 2 / 96
  let E := 256 / (24 * (1 - Real.tanh (101 / 100 : ℝ)))
  let J := 6 / finiteCurvatureBase ^ 2
  have hbase := finiteCurvatureBase_pos
  have hden := finiteDenominatorBase_pos
  refine ⟨2 * A * J + E * (2 * J ^ 2 + 18) + 1, by dsimp only [A, E, J]; positivity, ?_⟩
  intro p hp i x hix hx0
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hn1 : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast p.N_pos
  let u := 1 / (p.N : ℝ)
  have hu0 : 0 < u := one_div_pos.mpr hn
  have hu1 : u ≤ 1 := by exact (div_le_one hn).2 hn1
  have hNu : (p.N : ℝ) * u = 1 := by dsimp only [u]; field_simp [hn.ne']
  have hNu2 : (p.N : ℝ) * u ^ 2 ≤ 1 := by
    have heq : (p.N : ℝ) * u ^ 2 = u := by nlinarith only [congrArg (fun t : ℝ => t * u) hNu]
    exact heq.le.trans hu1
  have hq := local_q_bounds p hp
  have hqu : q p ≤ 2 / (p.N : ℝ) :=
    (CurieWeiss.tanh_le_self _ (div_nonneg (by linarith only [p.delta_pos]) hn.le)).trans
      (div_le_div_of_nonneg_right (by linarith only [p.delta_le]) hn.le)
  have hnq : (p.N : ℝ) * q p ≤ 2 := by nlinarith only [(le_div_iff₀ hn).1 hqu]
  have hnq2 : (p.N : ℝ) * q p ^ 2 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hnq hq.1
    nlinarith only [hm, hq.2.2]
  obtain ⟨r, _, _, hr0, hr1, hgr⟩ := finite_well_exists p hp
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hs := s_mem_Ioo p
  have hloc := finite_well_location_and_displacement p hp r hr hgr
  have hsqgap : s p ^ 2 - r ^ 2 ≤ J * q p := by
    calc
      _ ≤ 6 * q p / finiteCurvatureBase ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hbase)).2 (by nlinarith only [hloc.2.2.2])
      _ = J * q p := by dsimp only [J]; ring
  have hi := initial_abs_phase_control p hp i
  have hxabs : -x ≤ |position p i.val| := by
    rw [abs_of_neg (initial_position_neg p i hp)]
    linarith only [hix]
  have hz0 : 0 ≤ -x := by linarith only [hx0]
  have hz1 : -x ≤ 1 := hxabs.trans (hi.2.1.trans (by norm_num))
  have hxsq : (-x) ^ 2 ≤ 2 * s p ^ 2 :=
    (pow_le_pow_left₀ hz0 hxabs 2).trans hi.1
  have hVs := finiteV_saddle_bound p hp r hr hgr r ⟨hr0.le, le_rfl⟩
  have hVsN := mul_le_mul_of_nonneg_left hVs hn.le
  have hphase : (p.N : ℝ) * CurieWeiss.exactPotential p.N (1 + p.delta) (-x) ≤
      -((finiteCurvatureBase ^ 2 / 192) * (p.N : ℝ) * p.delta * (-x) ^ 2) +
        (2 * A * J + E * (2 * J ^ 2 + 18) + 1) := by
    by_cases hxr : -x ≤ r
    · have h := finiteV_saddle_bound p hp r hr hgr (-x) ⟨hz0, hxr⟩
      have hm := mul_le_mul_of_nonneg_left h hn.le
      have hc : 0 ≤ 2 * A * J + E * (2 * J ^ 2 + 18) + 1 := by dsimp only [A, E, J]; positivity
      have hnon := mul_nonneg (mul_nonneg hn.le p.delta_pos.le) (sq_nonneg (-x))
      have hnonA := mul_nonneg (by dsimp only [A]; positivity : 0 ≤ A) hnon
      dsimp only [A] at *
      nlinarith only [hm, hc, hnonA]
    · have hrx : r ≤ -x := le_of_not_ge hxr
      have hupper := finiteV_quartic_upper p hp r hr hgr (-x) ⟨hz0, hz1⟩
      have ht : |position p i.val| ≤ s p + u := by dsimp only [u]; linarith only [hi.2.2]
      have htsq := pow_le_pow_left₀ (abs_nonneg (position p i.val)) ht 2
      have hu2 : u ^ 2 ≤ u := by nlinarith only [mul_nonneg hu0.le (sub_nonneg.mpr hu1)]
      have hsu := mul_le_mul_of_nonneg_right hs.2.le hu0.le
      have hinitgap : |position p i.val| ^ 2 - s p ^ 2 ≤ 3 * u := by nlinarith only [htsq, hu2, hsu]
      have hzsq : (-x) ^ 2 ≤ |position p i.val| ^ 2 := pow_le_pow_left₀ hz0 hxabs 2
      have hgap : (-x) ^ 2 - r ^ 2 ≤ J * q p + 3 * u := by linarith only [hzsq, hinitgap, hsqgap]
      have hgap0 : 0 ≤ (-x) ^ 2 - r ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hr0.le hz0).2 hrx)
      have hgap2 := pow_le_pow_left₀ hgap0 hgap 2
      have htwosq : ((-x) ^ 2 - r ^ 2) ^ 2 ≤ 2 * J ^ 2 * q p ^ 2 + 18 * u ^ 2 := by
        nlinarith only [hgap2, sq_nonneg (J * q p - 3 * u)]
      have hgapN := mul_le_mul_of_nonneg_left htwosq hn.le
      have hqN := mul_le_mul_of_nonneg_left hnq2 (by positivity : 0 ≤ 2 * J ^ 2)
      have huN := mul_le_mul_of_nonneg_left hNu2 (by norm_num : (0 : ℝ) ≤ 18)
      have hgapEN := mul_le_mul_of_nonneg_left (show (p.N : ℝ) * ((-x) ^ 2 - r ^ 2) ^ 2 ≤ 2 * J ^ 2 + 18 by
        nlinarith only [hgapN, hqN, huN]) (by dsimp only [E]; positivity : 0 ≤ E)
      have hupperN := mul_le_mul_of_nonneg_left hupper hn.le
      have hrootlower : (-x) ^ 2 / 2 - J * q p ≤ r ^ 2 := by linarith only [hxsq, hsqgap]
      have hrootlowerN := mul_le_mul_of_nonneg_left hrootlower (mul_nonneg hn.le p.delta_pos.le)
      have hrootlowerNA := mul_le_mul_of_nonneg_left hrootlowerN (by dsimp only [A]; positivity : 0 ≤ A)
      have hqcost : (p.N : ℝ) * p.delta * q p ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hnq p.delta_pos.le
        nlinarith only [hm, p.delta_le]
      have hqcostA := mul_le_mul_of_nonneg_left hqcost (by dsimp only [A, J]; positivity : 0 ≤ A * J)
      dsimp only [A, E] at *
      nlinarith only [hupperN, hVsN, hgapEN, hrootlowerNA, hqcostA]
  simpa only [CurieWeiss.exactPotential_even, neg_sq] using hphase

/-- The actual adjusted diffusion saddle envelope reaches every nearest initial state. -/
private theorem adjusted_rounded_saddle_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters), 1 ≤ K p →
      ∀ (i : Initial p) (x : ℝ), position p i.val ≤ x → x ≤ 0 →
        Real.exp ((p.N : ℝ) *
          CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) x) ≤
          C * Real.exp (-(finiteCurvatureBase ^ 2 / 192) * x ^ 2 / w p ^ 2) := by
  obtain ⟨D, hD0, hD⟩ := finiteV_rounded_saddle_phase
  refine ⟨Real.exp D, Real.exp_pos _, ?_⟩
  intro p hp i x hix hx0
  have h := hD p hp i x hix hx0
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hlog := Real.log_nonneg (Real.one_le_cosh ((1 + p.delta) * x))
  have hwidth : 1 / w p ^ 2 = (p.N : ℝ) * p.delta := by rw [literal_width_sq, one_div_one_div]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold CurieWeiss.adjustedPotential
  rw [mul_sub, mul_div_cancel₀ _ hn.ne', div_eq_mul_one_div, hwidth]
  nlinarith only [h, hlog]

/-- The full endpoint-inclusive well and rounded-start saddle localization in (9), (11), (12). -/
theorem uniform_phase_localization :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧
      ∀ p : Parameters, K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (1 + p.delta)
        let UP : ℝ → ℝ := CurieWeiss.adjustedPotential p.N (1 + p.delta)
          (CurieWeiss.exactPotential p.N (1 + p.delta))
        (∀ x : ℝ, -1 ≤ x → x ≤ 0 →
          (x ^ 2 - s p ^ 2) ^ 2 / 12 ≤ FP x - FP (s p) ∧
          c * p.delta * (x + s p) ^ 2 ≤ FP x - FP (s p) ∧
          Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) ≤
            C * Real.exp (-c * (x + s p) ^ 2 / w p ^ 2)) ∧
        (∀ (i : Initial p) (x : ℝ), position p i.val ≤ x → x ≤ 0 →
          Real.exp ((p.N : ℝ) * FP x) + Real.exp ((p.N : ℝ) * UP x) ≤
            C * Real.exp (-c * x ^ 2 / w p ^ 2)) := by
  obtain ⟨cw, hcw, Cw, hCw, hw⟩ := adjusted_well_gaussian_envelope
  obtain ⟨Cs, hCs, hs⟩ := adjusted_rounded_saddle_envelope
  let c := min cw (min (finiteCurvatureBase ^ 2 / 192) (1 / 12))
  let C := Cw + (Real.exp 1 + Cs)
  have hbase := finiteCurvatureBase_pos
  have hc : 0 < c := lt_min hcw (lt_min (by positivity) (by norm_num))
  have hccw : c ≤ cw := min_le_left _ _
  have hcA : c ≤ finiteCurvatureBase ^ 2 / 192 := (min_le_right _ _).trans (min_le_left _ _)
  have hc12 : c ≤ 1 / 12 := (min_le_right _ _).trans (min_le_right _ _)
  have hc6 : c ≤ 1 / 6 := hc12.trans (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCwC : Cw ≤ C := by dsimp only [C]; linarith only [Real.exp_pos (1 : ℝ), hCs]
  have hCsC : Real.exp 1 + Cs ≤ C := by dsimp only [C]; linarith only [hCw]
  have henvelope (p : Parameters) (a b y : ℝ) (hab : a ≤ b) :
      Real.exp (-b * y ^ 2 / w p ^ 2) ≤ Real.exp (-a * y ^ 2 / w p ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hab (sq_nonneg y)
    have hd := div_le_div_of_nonneg_right (neg_le_neg hm) (sq_nonneg (w p))
    convert hd using 1 <;> ring
  refine ⟨c, hc, C, hC, 1, le_rfl, ?_⟩
  intro p hp
  dsimp only
  constructor
  · intro x hx0 hx1
    obtain ⟨hq, hg⟩ := entropy_phase_localization p x hx0 hx1
    have hcg := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc6 p.delta_pos.le) (sq_nonneg (x + s p))
    refine ⟨hq, by nlinarith only [hcg, hg], ?_⟩
    calc
      _ ≤ Cw * Real.exp (-cw * (x + s p) ^ 2 / w p ^ 2) := hw p hp x hx0 hx1
      _ ≤ Cw * Real.exp (-c * (x + s p) ^ 2 / w p ^ 2) :=
        mul_le_mul_of_nonneg_left (henvelope p c cw (x + s p) hccw) hCw.le
      _ ≤ C * Real.exp (-c * (x + s p) ^ 2 / w p ^ 2) :=
        mul_le_mul_of_nonneg_right hCwC (Real.exp_pos _).le
  · intro i x hix hx0
    have hF := entropy_rounded_saddle_envelope p hp i x hix hx0
    have hU := hs p hp i x hix hx0
    have hFc := mul_le_mul_of_nonneg_left (henvelope p c (1 / 12) x hc12) (Real.exp_pos (1 : ℝ)).le
    have hUc := mul_le_mul_of_nonneg_left (henvelope p c (finiteCurvatureBase ^ 2 / 192) x hcA) hCs.le
    have hsum := add_le_add (hF.trans hFc) (hU.trans hUc)
    have hlast := mul_le_mul_of_nonneg_right hCsC (Real.exp_pos (-c * x ^ 2 / w p ^ 2)).le
    nlinarith only [hsum, hlast]

private theorem literal_width_positive (p : Parameters) : 0 < w p := by
  unfold w
  exact one_div_pos.mpr (Real.sqrt_pos_of_pos (mul_pos (by exact_mod_cast p.N_pos) p.delta_pos))

private theorem literal_width_scaled_square (p : Parameters) :
    (p.N : ℝ) * p.delta * w p ^ 2 = 1 ∧ w p ^ 2 * K p = p.delta := by
  have hn : (p.N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt p.N_pos
  have hd := p.delta_pos.ne'
  simp only [literal_width_sq, K]
  constructor <;> field_simp [hn, hd] <;> ring

private theorem literal_width_small (p : Parameters) (hK : 16 ≤ K p) :
    w p ≤ Real.sqrt p.delta / 4 := by
  have hm := mul_le_mul_of_nonneg_right hK (sq_nonneg (w p))
  have heq := (literal_width_scaled_square p).2
  apply (sq_le_sq₀ (literal_width_positive p).le (by positivity : (0 : ℝ) ≤ Real.sqrt p.delta / 4)).1
  have hsqrt := Real.sq_sqrt p.delta_pos.le
  nlinarith only [hm, heq, hsqrt]

private theorem local_width_strip (p : Parameters) (hK : 16 ≤ K p) (x : ℝ)
    (hx : |x + s p| ≤ w p) :
    -1 ≤ x ∧ x ≤ 0 ∧ |x ^ 2 - s p ^ 2| ≤ 5 * Real.sqrt p.delta * w p := by
  have hs := s_mem_Ioo p
  have hroot : Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hslo := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs hroot
  have hshi := (s_bounds p).2
  have hsqrt0 := Real.sqrt_nonneg p.delta
  have hsqrt2 := Real.sq_sqrt p.delta_pos.le
  have hsqrtsmall : Real.sqrt p.delta ≤ 1 / 10 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by nlinarith only [p.delta_le]⟩
  have hslo' : Real.sqrt p.delta ≤ s p := by
    apply (sq_le_sq₀ hsqrt0 hs.1.le).1
    nlinarith only [hslo, hsqrt2, p.delta_pos]
  have hshi' : s p ≤ 2 * Real.sqrt p.delta := by
    apply (sq_le_sq₀ hs.1.le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p.delta)).1
    nlinarith only [hshi, hsqrt2, p.delta_pos]
  have hw := literal_width_small p hK
  have hxa := abs_le.mp hx
  have hx0 : x ≤ 0 := by linarith only [hxa.2, hslo', hw, hsqrt0]
  have hx1 : -1 ≤ x := by linarith only [hxa.1, hshi', hw, hsqrtsmall]
  have hdist : |x - s p| ≤ 5 * Real.sqrt p.delta := by
    rw [abs_of_nonpos (by linarith only [hx0, hs.1] : x - s p ≤ 0)]
    linarith only [hxa.1, hshi', hw, hsqrt0]
  refine ⟨hx1, hx0, ?_⟩
  have heq : x ^ 2 - s p ^ 2 = (x + s p) * (x - s p) := by ring
  rw [heq, abs_mul]
  have hm := mul_le_mul hx hdist (abs_nonneg _) (literal_width_positive p).le
  nlinarith only [hm]

private theorem literal_q_square_cost (p : Parameters) (hK : 1 ≤ K p) :
    (p.N : ℝ) * q p ^ 2 ≤ 1 := by
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hq := local_q_bounds p hK
  have hqu : q p ≤ 2 / (p.N : ℝ) :=
    (CurieWeiss.tanh_le_self _ (div_nonneg (by linarith only [p.delta_pos]) hn.le)).trans
      (div_le_div_of_nonneg_right (by linarith only [p.delta_le]) hn.le)
  have hnq : (p.N : ℝ) * q p ≤ 2 := by nlinarith only [(le_div_iff₀ hn).1 hqu]
  have hm := mul_le_mul_of_nonneg_right hnq hq.1
  nlinarith only [hm, hq.2.2]

private theorem adjusted_centered_scaled_identity (p : Parameters) (x y : ℝ) :
    (p.N : ℝ) *
      (CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) x -
        CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) y) =
      (p.N : ℝ) * (CurieWeiss.exactPotential p.N (1 + p.delta) x - CurieWeiss.exactPotential p.N (1 + p.delta) y) -
        (Real.log (Real.cosh ((1 + p.delta) * x)) - Real.log (Real.cosh ((1 + p.delta) * y))) := by
  have hn : (p.N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt p.N_pos
  unfold CurieWeiss.adjustedPotential
  field_simp [hn] <;> ring

/-- A fixed positive lower bound on the actual centered U profile throughout one well width. -/
theorem adjusted_well_local_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : Parameters), 16 ≤ K p →
      ∀ x : ℝ, |x + s p| ≤ w p →
        -1 ≤ x ∧ x ≤ 0 ∧ c ≤ Real.exp (-((p.N : ℝ) *
          (CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) x -
            CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) (s p)))) := by
  let E := 256 / (24 * (1 - Real.tanh (101 / 100 : ℝ)))
  let J := 6 / finiteCurvatureBase ^ 2
  let B := Real.log (Real.cosh (101 / 100 : ℝ))
  have hbase := finiteCurvatureBase_pos
  have hden := finiteDenominatorBase_pos
  refine ⟨Real.exp (-(E * (50 + 2 * J ^ 2) + B)), Real.exp_pos _, ?_⟩
  intro p hp x hx
  have hk1 : 1 ≤ K p := le_trans (by norm_num) hp
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hstrip := local_width_strip p hp x hx
  have hs := s_mem_Ioo p
  obtain ⟨r, _, _, hr0, hr1, hgr⟩ := finite_well_exists p hk1
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hloc := finite_well_location_and_displacement p hk1 r hr hgr
  have hsqgap0 : 0 ≤ s p ^ 2 - r ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ hr0.le hs.1.le).2 hloc.2.1)
  have hsqgap : s p ^ 2 - r ^ 2 ≤ J * q p := by
    calc
      _ ≤ 6 * q p / finiteCurvatureBase ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hbase)).2 (by nlinarith only [hloc.2.2.2])
      _ = J * q p := by dsimp only [J]; ring
  have hgapabs : |x ^ 2 - r ^ 2| ≤ 5 * Real.sqrt p.delta * w p + J * q p := by
    have heq : x ^ 2 - r ^ 2 = (x ^ 2 - s p ^ 2) + (s p ^ 2 - r ^ 2) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hstrip.2.2 (by simpa only [abs_of_nonneg hsqgap0] using hsqgap))
  have hgap2 := pow_le_pow_left₀ (abs_nonneg (x ^ 2 - r ^ 2)) hgapabs 2
  rw [sq_abs] at hgap2
  have hrootw : (5 * Real.sqrt p.delta * w p) ^ 2 = 25 * p.delta * w p ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt p.delta_pos.le]
    ring
  have htwosq : (x ^ 2 - r ^ 2) ^ 2 ≤ 50 * p.delta * w p ^ 2 + 2 * J ^ 2 * q p ^ 2 := by
    nlinarith only [hgap2, sq_nonneg (5 * Real.sqrt p.delta * w p - J * q p), hrootw]
  have hgapN := mul_le_mul_of_nonneg_left htwosq hn.le
  have hqN := mul_le_mul_of_nonneg_left (literal_q_square_cost p hk1) (by positivity : 0 ≤ 2 * J ^ 2)
  have hwN := (literal_width_scaled_square p).1
  have hgap_cost : (p.N : ℝ) * (x ^ 2 - r ^ 2) ^ 2 ≤ 50 + 2 * J ^ 2 := by
    nlinarith only [hgapN, hqN, hwN]
  have hEcost := mul_le_mul_of_nonneg_left hgap_cost (by dsimp only [E]; positivity : 0 ≤ E)
  have hupper := finiteV_quartic_upper p hk1 r hr hgr (-x)
    ⟨by linarith only [hstrip.2.1], by linarith only [hstrip.1]⟩
  rw [CurieWeiss.exactPotential_even, neg_sq] at hupper
  have hupperN := mul_le_mul_of_nonneg_left hupper hn.le
  have hmin := finiteV_quartic_bound p hk1 r hr hgr (s p) ⟨hs.1.le, hs.2.le⟩
  have hVrVs : CurieWeiss.exactPotential p.N (1 + p.delta) r ≤ CurieWeiss.exactPotential p.N (1 + p.delta) (s p) := by
    have hn0 := mul_nonneg (by positivity : 0 ≤ finiteCurvatureBase ^ 2 / 24) (sq_nonneg (s p ^ 2 - r ^ 2))
    linarith only [hmin, hn0]
  have hVrVsN := mul_le_mul_of_nonneg_left hVrVs hn.le
  have hβ : 0 < 1 + p.delta := by linarith only [p.delta_pos]
  have hcosh : Real.cosh ((1 + p.delta) * s p) ≤ Real.cosh (101 / 100 : ℝ) := by
    apply Real.cosh_le_cosh.2
    rw [abs_mul, abs_of_pos hβ, abs_of_pos hs.1, abs_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
    exact (mul_le_mul_of_nonneg_left hs.2.le hβ.le).trans (by linarith only [p.delta_le])
  have hlogs : Real.log (Real.cosh ((1 + p.delta) * s p)) ≤ B := Real.log_le_log (Real.cosh_pos _) hcosh
  have hlogx : 0 ≤ Real.log (Real.cosh ((1 + p.delta) * x)) := Real.log_nonneg (Real.one_le_cosh _)
  have hid := adjusted_centered_scaled_identity p x (s p)
  have hphase : (p.N : ℝ) *
      (CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) x -
        CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) (s p)) ≤
      E * (50 + 2 * J ^ 2) + B := by
    dsimp only [E] at hEcost ⊢
    nlinarith only [hid, hupperN, hEcost, hVrVsN, hlogs, hlogx]
  refine ⟨hstrip.1, hstrip.2.1, ?_⟩
  apply Real.exp_le_exp.mpr
  linarith only [hphase]
private theorem physical_amplitude_le_two (p : Parameters) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) : CurieWeiss.exactAmplitude p.N (1 + p.delta) x ≤ 2 := by
  rw [CurieWeiss.exactAmplitude_expansion p.N (1 + p.delta) x p.N_pos]
  have hp := mul_le_mul_of_nonneg_left
    (by linarith only [Real.tanh_lt_one ((1 + p.delta) * (x + 1 / (p.N : ℝ)))] :
      1 + Real.tanh ((1 + p.delta) * (x + 1 / (p.N : ℝ))) ≤ 2)
    (sub_nonneg.mpr hx.2)
  have hm := mul_le_mul_of_nonneg_left
    (by linarith only [Real.neg_one_lt_tanh ((1 + p.delta) * (x - 1 / (p.N : ℝ)))] :
      1 - Real.tanh ((1 + p.delta) * (x - 1 / (p.N : ℝ))) ≤ 2)
    (by linarith only [hx.1] : 0 ≤ 1 + x)
  linarith only [hp, hm]

private theorem physical_cosh_le_fixed (p : Parameters) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) : Real.cosh ((1 + p.delta) * x) ≤ Real.cosh (101 / 100 : ℝ) := by
  have hβ : 0 < 1 + p.delta := by linarith only [p.delta_pos]
  apply Real.cosh_le_cosh.2
  rw [abs_mul, abs_of_pos hβ, abs_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  exact (mul_le_mul_of_nonneg_left hxabs hβ.le).trans (by linarith only [p.delta_le])

private theorem finiteU_continuousOn (p : Parameters) :
    ContinuousOn (CurieWeiss.adjustedPotential p.N (1 + p.delta)
      (CurieWeiss.exactPotential p.N (1 + p.delta))) (Icc (-1 : ℝ) 1) := by
  unfold CurieWeiss.adjustedPotential
  exact (finiteV_continuousOn p).sub
    ((((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      (fun x => ne_of_gt (Real.cosh_pos ((1 + p.delta) * x)))).continuousOn).div_const _)

/-- The actual centered diffusion well mass is bounded below by a fixed multiple of w. -/
theorem diffusion_well_mass_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧ ∀ (p : Parameters), K0 ≤ K p →
      c * w p ≤ Real.exp ((p.N : ℝ) *
        CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta)) (s p)) * WD p := by
  obtain ⟨c, hc, hlocal⟩ := adjusted_well_local_lower
  let k := 1 / (2 * Real.cosh (101 / 100 : ℝ))
  have hk : 0 < k := one_div_pos.mpr (mul_pos (by norm_num) (Real.cosh_pos _))
  refine ⟨2 * k * c, mul_pos (mul_pos (by norm_num) hk) hc, 16, by norm_num, ?_⟩
  intro p hp
  have h16 : 16 ≤ K p := hp
  let UP := CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta))
  let f : ℝ → ℝ := fun x =>
    (CurieWeiss.exactAmplitude p.N (1 + p.delta) x * Real.cosh ((1 + p.delta) * x))⁻¹ *
      Real.exp (-((p.N : ℝ) * (UP x - UP (s p))))
  have hpos (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < f x := by
    exact mul_pos (inv_pos.mpr (mul_pos
      (CurieWeiss.exactAmplitude_pos p.N (1 + p.delta) x p.N_pos hx.1 hx.2) (Real.cosh_pos _))) (Real.exp_pos _)
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := by
    apply (((CurieWeiss.continuous_exactAmplitude p.N (1 + p.delta)).continuousOn.mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn).inv₀
      (fun (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) => ne_of_gt (mul_pos
        (CurieWeiss.exactAmplitude_pos p.N (1 + p.delta) x p.N_pos hx.1 hx.2) (Real.cosh_pos _)))).mul
    exact (continuousOn_const.mul ((finiteU_continuousOn p).sub continuousOn_const)).neg.rexp
  have hf0 : ContinuousOn f (Icc (-1 : ℝ) 0) :=
    hf.mono (fun (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) => ⟨hx.1, hx.2.trans (by norm_num)⟩)
  have hfi : IntervalIntegrable f volume (-1 : ℝ) 0 := hf0.intervalIntegrable_of_Icc (by norm_num)
  let a := -s p - w p
  let b := -s p + w p
  have hw := literal_width_positive p
  have haw : |a + s p| ≤ w p := by
    have heq : a + s p = -w p := by dsimp only [a]; ring
    simpa only [heq, abs_neg, abs_of_pos hw] using (le_rfl : w p ≤ w p)
  have hbw : |b + s p| ≤ w p := by
    have heq : b + s p = w p := by dsimp only [b]; ring
    simpa only [heq, abs_of_pos hw] using (le_rfl : w p ≤ w p)
  have ha := local_width_strip p h16 a haw
  have hb := local_width_strip p h16 b hbw
  have hab : a ≤ b := by dsimp only [a, b]; linarith only [hw]
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 0 := fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2.1⟩
  have hlocalf (x : ℝ) (hx : x ∈ Icc a b) : k * c ≤ f x := by
    have hxw : |x + s p| ≤ w p := by
      apply abs_le.mpr
      dsimp only [a, b] at hx
      constructor <;> linarith only [hx.1, hx.2]
    have hx0 := hsub hx
    have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨hx0.1, hx0.2.trans (by norm_num)⟩
    have hApos := CurieWeiss.exactAmplitude_pos p.N (1 + p.delta) x p.N_pos hx1.1 hx1.2
    have hprod := mul_le_mul (physical_amplitude_le_two p x hx1) (physical_cosh_le_fixed p x hx1)
      (Real.cosh_pos _).le (by norm_num : (0 : ℝ) ≤ 2)
    have hinv : k ≤ (CurieWeiss.exactAmplitude p.N (1 + p.delta) x * Real.cosh ((1 + p.delta) * x))⁻¹ := by
      simpa only [k, one_div] using one_div_le_one_div_of_le (mul_pos hApos (Real.cosh_pos _)) hprod
    exact mul_le_mul hinv (hlocal p h16 x hxw).2.2 hc.le
      (inv_pos.mpr (mul_pos hApos (Real.cosh_pos _))).le
  have hstripI : (b - a) * (k * c) ≤ ∫ x in a..b, f x := by
    calc
      _ = ∫ _x in a..b, k * c := by simp only [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((hf0.mono hsub).intervalIntegrable_of_Icc hab) hlocalf
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc (-1 : ℝ) 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hpos x ⟨hx.1.le, hx.2.trans (by norm_num)⟩).le
  have hwhole := intervalIntegral.integral_mono_interval ha.1 hab hb.2.1 hnon hfi
  have hnorm : Real.exp ((p.N : ℝ) * UP (s p)) * WD p = ∫ x in (-1 : ℝ)..0, f x := by
    simp only [WD, beta]
    rw [← intervalIntegral.integral_const_mul]
    apply congrArg (fun G : ℝ → ℝ => ∫ x in (-1 : ℝ)..0, G x)
    funext x
    change Real.exp ((p.N : ℝ) * UP (s p)) *
      ((CurieWeiss.exactAmplitude p.N (1 + p.delta) x * Real.cosh ((1 + p.delta) * x))⁻¹ *
        Real.exp (-((p.N : ℝ) * UP x))) = f x
    dsimp only [f]
    rw [mul_left_comm (Real.exp _) _ (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  change (2 * k * c) * w p ≤ Real.exp ((p.N : ℝ) * UP (s p)) * WD p
  rw [hnorm]
  dsimp only [a, b] at hstripI
  nlinarith only [hstripI, hwhole]

private theorem finiteV_zero_lower (p : Parameters) (hK : 1 ≤ K p)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hgr : CurieWeiss.effectiveTanh p.N (1 + p.delta) r = r)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
    -(3 * (256 / (6 * (1 - Real.tanh (101 / 100 : ℝ)))) / 2) * p.delta * x ^ 2 ≤
      CurieWeiss.exactPotential p.N (1 + p.delta) x := by
  let D := 256 / (6 * (1 - Real.tanh (101 / 100 : ℝ)))
  have hden := finiteDenominatorBase_pos
  have hD : 0 < D := by dsimp only [D]; positivity
  let H : ℝ → ℝ := fun y => CurieWeiss.exactPotential p.N (1 + p.delta) y + (D * r ^ 2 / 2) * y ^ 2
  have hc : ContinuousOn H (Icc (0 : ℝ) r) := by
    exact ((finiteV_continuousOn p).mono
      (fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) r) => ⟨by linarith only [hy.1], hy.2.trans hr.2.le⟩)).add (by fun_prop)
  have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H
      (-CurieWeiss.exactDrift p.N (1 + p.delta) y / CurieWeiss.exactAmplitude p.N (1 + p.delta) y + D * r ^ 2 * y) y := by
    convert (CurieWeiss.hasDerivAt_exactPotential p.N (1 + p.delta) y p.N_pos hy).add
      (((hasDerivAt_id y).pow 2).const_mul (D * r ^ 2 / 2)) using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq]
      ring
  have hm : MonotoneOn H (Icc (0 : ℝ) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hc
    · intro y hy
      have hy' := interior_subset hy
      exact (hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hy1 : y ≤ 1 := hy'.2.trans hr.2.le
      have hsq : y ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hy'.1 hr.1.le).2 hy'.2
      have hh := (abs_le.mp (finiteV_slope_abs p hK r hr hgr y ⟨hy'.1, hy1⟩)).1
      rw [abs_of_nonpos (sub_nonpos.mpr hsq)] at hh
      have hnon := mul_nonneg hD.le (pow_nonneg hy'.1 3)
      rw [(hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).deriv]
      dsimp only [D] at *
      nlinarith only [hh, hnon]
  have h := hm ⟨le_rfl, hr.1.le⟩ hx hx.1
  change H 0 ≤ H x at h
  dsimp only [H] at h
  simp only [CurieWeiss.exactPotential_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
  have hloc := finite_well_location_and_displacement p hK r hr hgr
  have hr2 : r ^ 2 ≤ 3 * p.delta :=
    ((sq_le_sq₀ hr.1.le (s_mem_Ioo p).1.le).2 hloc.2.1).trans (s_bounds p).2
  have hprod := mul_le_mul_of_nonneg_right hr2 (sq_nonneg x)
  have hprodD := mul_le_mul_of_nonneg_left hprod hD.le
  dsimp only [D] at h hprodD
  nlinarith only [h, hprodD]

private theorem entropy_zero_lower (p : Parameters) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
    -(p.delta / 2) * x ^ 2 ≤ CurieWeiss.entropyPotential (1 + p.delta) x := by
  let H : ℝ → ℝ := fun y => CurieWeiss.entropyPotential (1 + p.delta) y + (p.delta / 2) * y ^ 2
  have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt H (Real.artanh y - y) y := by
    convert (CurieWeiss.hasDerivAt_entropyPotential (1 + p.delta) y hy).add
      (((hasDerivAt_id y).pow 2).const_mul (p.delta / 2)) using 1
    · rfl
    · simp only [CurieWeiss.thermodynamicSlope, Pi.pow_apply, id_eq]
      ring
  have hm : MonotoneOn H (Icc (0 : ℝ) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      ((CurieWeiss.continuous_entropyPotential (1 + p.delta)).add (by fun_prop)).continuousOn
    · intro y hy
      have hy' := interior_subset hy
      exact (hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      change 0 ≤ deriv H y
      rw [(hd y ⟨by linarith only [hy'.1], hy'.2.trans_lt hr.2⟩).deriv]
      have hl := CurieWeiss.artanh_cubic_lower y hy'.1 (hy'.2.trans_lt hr.2)
      linarith only [hl, pow_nonneg hy'.1 3]
  have h := hm ⟨le_rfl, hr.1.le⟩ hx hx.1
  change H 0 ≤ H x at h
  dsimp only [H] at h
  simp only [CurieWeiss.entropyPotential_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
  linarith only [h]

/-- Both actual saddle profiles have fixed positive lower bounds on one width below zero. -/
theorem local_saddle_profiles_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧ ∀ (p : Parameters), K0 ≤ K p →
      ∀ x : ℝ, -w p ≤ x → x ≤ 0 →
        c ≤ Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (1 + p.delta) x) ∧
        c ≤ Real.exp ((p.N : ℝ) * CurieWeiss.adjustedPotential p.N (1 + p.delta)
          (CurieWeiss.exactPotential p.N (1 + p.delta)) x) := by
  let D := 256 / (6 * (1 - Real.tanh (101 / 100 : ℝ)))
  let B := Real.log (Real.cosh (101 / 100 : ℝ))
  have hden := finiteDenominatorBase_pos
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨min (Real.exp (-1 / 2 : ℝ)) (Real.exp (-(3 * D / 2 + B))),
    lt_min (Real.exp_pos _) (Real.exp_pos _), 16, by norm_num, ?_⟩
  intro p hp x hxw hx0
  have hk1 : 1 ≤ K p := le_trans (by norm_num) hp
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hdeltapos := p.delta_pos
  obtain ⟨r, hrlo, _, hr0, hr1, hgr⟩ := finite_well_exists p hk1
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hzr : -x ≤ r := by
    have hw := literal_width_small p hp
    have hroot0 := Real.sqrt_nonneg p.delta
    linarith only [hxw, hw, hrlo, hroot0]
  have hz0 : 0 ≤ -x := by linarith only [hx0]
  have hxphys : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [hzr, hr1], hx0.trans (by norm_num)⟩
  have hzwidth : (-x) ^ 2 ≤ w p ^ 2 := (sq_le_sq₀ hz0 (literal_width_positive p).le).2 (by linarith only [hxw])
  have hcost := mul_le_mul_of_nonneg_left hzwidth (mul_nonneg hn.le p.delta_pos.le)
  have hwcost := (literal_width_scaled_square p).1
  have hF := entropy_zero_lower p r hr (-x) ⟨hz0, hzr⟩
  have hV := finiteV_zero_lower p hk1 r hr hgr (-x) ⟨hz0, hzr⟩
  rw [CurieWeiss.entropyPotential_even, neg_sq] at hF
  rw [CurieWeiss.exactPotential_even, neg_sq] at hV
  have hFN := mul_le_mul_of_nonneg_left hF hn.le
  have hVN := mul_le_mul_of_nonneg_left hV hn.le
  have hcostD := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 3 * D / 2)
  have hwcostD := congrArg (fun t : ℝ => (3 * D / 2) * t) hwcost
  have hcosh := physical_cosh_le_fixed p x hxphys
  have hlog : Real.log (Real.cosh ((1 + p.delta) * x)) ≤ B := Real.log_le_log (Real.cosh_pos _) hcosh
  constructor
  · apply (min_le_left _ _).trans
    apply Real.exp_le_exp.mpr
    rw [neg_sq] at hcost
    nlinarith only [hFN, hcost, hwcost]
  · apply (min_le_right _ _).trans
    apply Real.exp_le_exp.mpr
    unfold CurieWeiss.adjustedPotential
    rw [mul_sub, mul_div_cancel₀ _ hn.ne']
    rw [neg_sq] at hcostD
    dsimp only [D] at *
    nlinarith only [hVN, hcostD, hwcostD, hlog]


private theorem initial_precedes_one_width (p : Parameters) (hK : 16 ≤ K p) (i : Initial p) :
    position p i.val ≤ -w p := by
  have hk1 : 1 ≤ K p := le_trans (by norm_num) hK
  have hs := s_mem_Ioo p
  have hroot : Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hslo := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs hroot
  have hss : s p ^ 2 ≤ s p := by nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hinv : 1 / (p.N : ℝ) ≤ p.delta ^ 2 :=
    (div_le_iff₀ hn).2 (by simpa only [K, mul_comm] using hk1)
  have hd2 := mul_le_mul_of_nonneg_left p.delta_le p.delta_pos.le
  have hinvs : 1 / (p.N : ℝ) ≤ s p / 4 := by nlinarith only [hinv, hd2, hslo, hss, hs.1]
  have hsqrt2 := Real.sq_sqrt p.delta_pos.le
  have hsqrt : Real.sqrt p.delta ≤ s p := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hs.1.le).1
    nlinarith only [hsqrt2, hslo, p.delta_pos]
  have hw := literal_width_small p hK
  have hi := (abs_le.mp (initial_rounding p i)).2
  linarith only [hi, hinvs, hw, hsqrt, hs.1]

/-- The actual one-sided diffusion saddle mass RD/N is at least a fixed multiple of w. -/
theorem diffusion_saddle_mass_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧ ∀ (p : Parameters), K0 ≤ K p →
      ∀ i : Initial p, c * w p ≤ RD p i / (p.N : ℝ) := by
  obtain ⟨c, hc, K1, hK1, hlocal⟩ := local_saddle_profiles_lower
  refine ⟨c, hc, max 16 K1, (by exact le_trans (by norm_num) (le_max_left _ _)), ?_⟩
  intro p hp i
  have h16 : 16 ≤ K p := (le_max_left _ _).trans hp
  have h1 : K1 ≤ K p := (le_max_right _ _).trans hp
  have hk1 : 1 ≤ K p := le_trans (by norm_num) h16
  have hn : (p.N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt p.N_pos
  let UP := CurieWeiss.adjustedPotential p.N (1 + p.delta) (CurieWeiss.exactPotential p.N (1 + p.delta))
  let f : ℝ → ℝ := fun x => Real.cosh ((1 + p.delta) * x) * Real.exp ((p.N : ℝ) * UP x)
  have hi := position_bounds p i.val
  have hineg := initial_position_neg p i hk1
  have hstart := initial_precedes_one_width p h16 i
  have hw := literal_width_positive p
  have hab : -w p ≤ (0 : ℝ) := by linarith only [hw]
  have hsub : Icc (position p i.val) (0 : ℝ) ⊆ Icc (-1 : ℝ) 1 :=
    fun x hx => ⟨hi.1.trans hx.1, hx.2.trans (by norm_num)⟩
  have hf : ContinuousOn f (Icc (position p i.val) (0 : ℝ)) := by
    apply (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn.mul
    exact (continuousOn_const.mul ((finiteU_continuousOn p).mono hsub)).rexp
  have hfi : IntervalIntegrable f volume (position p i.val) 0 := hf.intervalIntegrable_of_Icc hineg.le
  have hsubw : Icc (-w p) (0 : ℝ) ⊆ Icc (position p i.val) 0 :=
    fun x hx => ⟨hstart.trans hx.1, hx.2⟩
  have hlocalf (x : ℝ) (hx : x ∈ Icc (-w p) (0 : ℝ)) : c ≤ f x := by
    have h := (hlocal p h1 x hx.1 hx.2).2
    have hH := mul_le_mul_of_nonneg_right (Real.one_le_cosh ((1 + p.delta) * x))
      (Real.exp_pos ((p.N : ℝ) * UP x)).le
    change c ≤ Real.cosh ((1 + p.delta) * x) * Real.exp ((p.N : ℝ) * UP x)
    calc
      c ≤ Real.exp ((p.N : ℝ) * UP x) := h
      _ ≤ _ := by simpa only [one_mul] using hH
  have hstrip : c * w p ≤ ∫ x in (-w p)..(0 : ℝ), f x := by
    calc
      _ = ∫ _x in (-w p)..(0 : ℝ), c := by simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg]; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((hf.mono hsubw).intervalIntegrable_of_Icc hab) hlocalf
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc (position p i.val) 0)] f :=
    Filter.Eventually.of_forall (fun x => mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le)
  have hwhole := intervalIntegral.integral_mono_interval hstart hab le_rfl hnon hfi
  have hscale : RD p i / (p.N : ℝ) = ∫ x in position p i.val..(0 : ℝ), f x := by
    simp only [RD, beta]
    change ((p.N : ℝ) * (∫ x in position p i.val..(0 : ℝ), f x)) / (p.N : ℝ) = _
    field_simp [hn]
  rw [hscale]
  exact hstrip.trans hwhole

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
