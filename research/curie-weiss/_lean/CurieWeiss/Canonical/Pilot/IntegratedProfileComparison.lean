module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.PhaseSymmetry
import CurieWeiss.Canonical.Pilot.PhaseLocalization
import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison
import CurieWeiss.Canonical.Pilot.GaussianMoments
import CurieWeiss.FinitePhaseBounds

open Set Filter MeasureTheory
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- The literal finite-size parameter has a bound valid on the whole
Parameters carrier; no large-K hypothesis is needed for cost bookkeeping. -/
theorem q_nonneg_and_le_two_div_N (p : Parameters) :
    0 ≤ q p ∧ q p ≤ 2 / (p.N : ℝ) := by
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hd1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hu : 0 ≤ (1 + p.delta) / (p.N : ℝ) :=
    div_nonneg (by linarith only [p.delta_pos]) hn.le
  constructor
  · exact CurieWeiss.tanh_nonneg_of_nonneg _ hu
  · calc
      q p ≤ (1 + p.delta) / (p.N : ℝ) := CurieWeiss.tanh_le_self _ hu
      _ ≤ 2 / (p.N : ℝ) := div_le_div_of_nonneg_right (by linarith only [hd1]) hn.le

/-- Exact substitution of the literal width into the four-term cost in (14). -/
theorem centered_phase_cost_identity (p : Parameters) :
    (p.N : ℝ) *
      (p.delta ^ 3 * w p ^ 4 +
        q p * p.delta ^ 2 * Real.sqrt p.delta * w p ^ 3 +
        q p ^ 2 * p.delta ^ 2 * w p ^ 2 +
        Real.sqrt p.delta * w p / (p.N : ℝ) ^ 3) =
      p.delta / (p.N : ℝ) + q p * p.delta / Real.sqrt (p.N : ℝ) +
        q p ^ 2 * p.delta + 1 / ((p.N : ℝ) ^ 2 * Real.sqrt (p.N : ℝ)) := by
  simpa only [w] using gaussian_four_term_width_cost (p.N : ℝ) p.delta (q p)
    (Nat.cast_pos.mpr p.N_pos) p.delta_pos

/-- The four-term centered-phase cost is uniformly at most 8/N on the
actual Parameters carrier, retaining the literal finite-size q and width. -/
theorem centered_phase_cost_le_eight_div_N (p : Parameters) :
    (p.N : ℝ) *
      (p.delta ^ 3 * w p ^ 4 +
        q p * p.delta ^ 2 * Real.sqrt p.delta * w p ^ 3 +
        q p ^ 2 * p.delta ^ 2 * w p ^ 2 +
        Real.sqrt p.delta * w p / (p.N : ℝ) ^ 3) ≤ 8 / (p.N : ℝ) := by
  rw [centered_phase_cost_identity]
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hn1 : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hd1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hs1 : 1 ≤ Real.sqrt (p.N : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  obtain ⟨hq0, hq2⟩ := q_nonneg_and_le_two_div_N p
  have hterm1 : p.delta / (p.N : ℝ) ≤ 1 / (p.N : ℝ) :=
    div_le_div_of_nonneg_right hd1 hn.le
  have hprod : q p * p.delta ≤ q p := mul_le_of_le_one_right hq0 hd1
  have hterm2 : q p * p.delta / Real.sqrt (p.N : ℝ) ≤ 2 / (p.N : ℝ) :=
    (div_le_self (mul_nonneg hq0 p.delta_pos.le) hs1).trans (hprod.trans hq2)
  have hterm3 : q p ^ 2 * p.delta ≤ 4 / (p.N : ℝ) := by
    calc
      _ ≤ q p ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hd1
      _ ≤ (2 / (p.N : ℝ)) ^ 2 := pow_le_pow_left₀ hq0 hq2 2
      _ = (4 / (p.N : ℝ)) / (p.N : ℝ) := by ring
      _ ≤ 4 / (p.N : ℝ) := div_le_self (div_nonneg (by norm_num) hn.le) hn1
  have hterm4 : 1 / ((p.N : ℝ) ^ 2 * Real.sqrt (p.N : ℝ)) ≤ 1 / (p.N : ℝ) := by
    calc
      _ = (1 / (p.N : ℝ) ^ 2) / Real.sqrt (p.N : ℝ) := (div_div _ _ _).symm
      _ ≤ 1 / (p.N : ℝ) ^ 2 := div_le_self (by positivity) hs1
      _ = (1 / (p.N : ℝ)) / (p.N : ℝ) := by rw [div_div, pow_two]
      _ ≤ 1 / (p.N : ℝ) := div_le_self (by positivity) hn1
  calc
    _ ≤ 1 / (p.N : ℝ) + 2 / (p.N : ℝ) + 4 / (p.N : ℝ) + 1 / (p.N : ℝ) :=
      add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ = 8 / (p.N : ℝ) := by ring

/-- Integrating the actual four-term polynomial remainder against a Gaussian
costs C(c)w/N. This does not assert domination of the exponential profiles. -/
theorem centered_phase_polynomial_gaussian_integral (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters) (center : ℝ),
      Integrable (fun x : ℝ =>
        (p.delta ^ 3 * |x - center| ^ 4 +
          q p * p.delta ^ 2 * Real.sqrt p.delta * |x - center| ^ 3 +
          q p ^ 2 * p.delta ^ 2 * |x - center| ^ 2 +
          (Real.sqrt p.delta / (p.N : ℝ) ^ 3) * |x - center|) *
        Real.exp (-c * (x - center) ^ 2 / w p ^ 2)) ∧
      (p.N : ℝ) * (∫ x : ℝ,
        (p.delta ^ 3 * |x - center| ^ 4 +
          q p * p.delta ^ 2 * Real.sqrt p.delta * |x - center| ^ 3 +
          q p ^ 2 * p.delta ^ 2 * |x - center| ^ 2 +
          (Real.sqrt p.delta / (p.N : ℝ) ^ 3) * |x - center|) *
        Real.exp (-c * (x - center) ^ 2 / w p ^ 2)) ≤ C * w p / (p.N : ℝ) := by
  obtain ⟨C0, hC0, hmoment⟩ := gaussian_four_term_integral c hc
  refine ⟨8 * C0, mul_pos (by norm_num) hC0, ?_⟩
  intro p center
  have hd : 0 < p.delta := p.delta_pos
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hw : 0 < w p := by
    unfold w
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hn p.delta_pos))
  obtain ⟨hq0, _⟩ := q_nonneg_and_le_two_div_N p
  obtain ⟨hint, hbound⟩ := hmoment center (w p) hw
    (p.delta ^ 3) (q p * p.delta ^ 2 * Real.sqrt p.delta)
    (q p ^ 2 * p.delta ^ 2) (Real.sqrt p.delta / (p.N : ℝ) ^ 3)
    (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨hint, ?_⟩
  have hcost : (p.N : ℝ) *
      (p.delta ^ 3 * w p ^ 4 +
        q p * p.delta ^ 2 * Real.sqrt p.delta * w p ^ 3 +
        q p ^ 2 * p.delta ^ 2 * w p ^ 2 +
        (Real.sqrt p.delta / (p.N : ℝ) ^ 3) * w p) ≤ 8 / (p.N : ℝ) := by
    convert centered_phase_cost_le_eight_div_N p using 1 <;> ring
  calc
    _ ≤ (p.N : ℝ) * (C0 * w p *
        (p.delta ^ 3 * w p ^ 4 +
          q p * p.delta ^ 2 * Real.sqrt p.delta * w p ^ 3 +
          q p ^ 2 * p.delta ^ 2 * w p ^ 2 +
          (Real.sqrt p.delta / (p.N : ℝ) ^ 3) * w p)) :=
      mul_le_mul_of_nonneg_left hbound hn.le
    _ = (C0 * w p) * ((p.N : ℝ) *
        (p.delta ^ 3 * w p ^ 4 +
          q p * p.delta ^ 2 * Real.sqrt p.delta * w p ^ 3 +
          q p ^ 2 * p.delta ^ 2 * w p ^ 2 +
          (Real.sqrt p.delta / (p.N : ℝ) ^ 3) * w p)) := by ring
    _ ≤ (C0 * w p) * (8 / (p.N : ℝ)) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hC0.le hw.le)
    _ = _ := by ring


private theorem exp_difference_le_abs_difference (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hordered (u v : ℝ) (hvu : v ≤ u) :
      |Real.exp u - Real.exp v| ≤ |u - v| * (Real.exp u + Real.exp v) := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v - u))
      (Real.exp_pos u).le
    have he : Real.exp (v - u) * Real.exp u = Real.exp v := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at H
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hp : 0 ≤ (u - v) * Real.exp v :=
      mul_nonneg (sub_nonneg.mpr hvu) (Real.exp_pos v).le
    nlinarith only [H, hp]
  rcases le_total b a with h | h
  · exact hordered a b h
  · calc
      _ = |Real.exp b - Real.exp a| := abs_sub_comm _ _
      _ ≤ |b - a| * (Real.exp b + Real.exp a) := hordered b a h
      _ = _ := by rw [abs_sub_comm, add_comm]

private theorem comparison_well_window (p : Parameters) (x : ℝ)
    (hx : x ∈ Icc (-s p - Real.sqrt p.delta / 4) (-s p + Real.sqrt p.delta / 4)) :
    x ∈ Ioo (-1 : ℝ) 0 ∧ |x + s p| ≤ Real.sqrt p.delta / 4 := by
  have hr0 := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hs := s_mem_Ioo p
  have hden : 0 < 1 + 3 * p.delta := by linarith only [p.delta_pos]
  have hδroot : p.delta ≤ 3 * p.delta / (1 + 3 * p.delta) := by
    apply (le_div_iff₀ hden).2
    have H := mul_le_mul_of_nonneg_left
      (show 1 + 3 * p.delta ≤ 3 by linarith only [p.delta_le]) p.delta_pos.le
    nlinarith only [H]
  have hδs := hδroot.trans (s_bounds p).1
  have hrs : Real.sqrt p.delta ≤ s p := by nlinarith only [hr0, hr2, hs.1, hδs]
  have hrsmall : Real.sqrt p.delta ≤ 1 / 10 := by nlinarith only [hr0, hr2, p.delta_le]
  have hsquarter := s_lt_quarter p
  constructor
  · constructor <;> linarith only [hx.1, hx.2, hrs, hs.1, hsquarter, hrsmall]
  · exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

private theorem comparison_potential_continuity (p : Parameters) (x : ℝ)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (CurieWeiss.entropyPotential (beta p)) x ∧
    ContinuousAt (CurieWeiss.adjustedPotential p.N (beta p)
      (CurieWeiss.exactPotential p.N (beta p))) x := by
  constructor
  · exact (CurieWeiss.hasDerivAt_entropyPotential (beta p) x hx).continuousAt
  · change ContinuousAt (fun y => CurieWeiss.exactPotential p.N (beta p) y -
      Real.log (Real.cosh (beta p * y)) / (p.N : ℝ)) x
    exact (CurieWeiss.hasDerivAt_exactPotential p.N (beta p) x p.N_pos hx).continuousAt.sub
      ((CurieWeiss.hasDerivAt_log_cosh (beta p) x).continuousAt.div_const (p.N : ℝ))

private theorem comparison_interval_integral (f g : ℝ → ℝ) (a b D : ℝ)
    (hab : a ≤ b) (hD : 0 ≤ D) (hf : IntervalIntegrable f volume a b)
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x)
    (hfg : ∀ x ∈ Icc a b, f x ≤ D * g x) :
    (∫ x in a..b, f x) ≤ D * (∫ x : ℝ, g x) := by
  calc
    _ ≤ ∫ x in a..b, D * g x :=
      intervalIntegral.integral_mono_on hab hf (hg.const_mul D).intervalIntegrable hfg
    _ = D * (∫ x in a..b, g x) := intervalIntegral.integral_const_mul _ _
    _ ≤ D * (∫ x : ℝ, g x) := by
      apply mul_le_mul_of_nonneg_left _ hD
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)

/-- Actual centered profile comparison, equation (14), obtained from the
admitted phase envelopes and centered comparison with the literal width and q. -/
theorem integrated_centered_profile_comparison :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let UP : ℝ → ℝ := CurieWeiss.adjustedPotential p.N (beta p)
          (CurieWeiss.exactPotential p.N (beta p))
        let cost : ℝ := (p.N : ℝ) *
          (p.delta ^ 3 * w p ^ 4 +
            q p * p.delta ^ 2 * Real.sqrt p.delta * w p ^ 3 +
            q p ^ 2 * p.delta ^ 2 * w p ^ 2 +
            Real.sqrt p.delta * w p / (p.N : ℝ) ^ 3)
        cost = p.delta / (p.N : ℝ) +
          q p * p.delta / Real.sqrt (p.N : ℝ) + q p ^ 2 * p.delta +
          1 / ((p.N : ℝ) ^ 2 * Real.sqrt (p.N : ℝ)) ∧
        cost ≤ C / (p.N : ℝ) ∧
        (∫ x in (-s p - Real.sqrt p.delta / 4)..(-s p + Real.sqrt p.delta / 4),
          |Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) -
            Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))|) ≤
          C * w p / (p.N : ℝ) ∧
        (∫ x in position p i.val..0, Real.cosh (beta p * x) *
          |Real.exp ((p.N : ℝ) * UP x) - Real.exp ((p.N : ℝ) * FP x)|) ≤
          C * w p / (p.N : ℝ) := by
  obtain ⟨c, hc, C3, hC3, K3, hK3, hphase⟩ := uniform_phase_localization
  obtain ⟨C4, hC4, K4, hK4, hcompare⟩ := centered_phase_comparison
  obtain ⟨M, hM, hmoment⟩ := centered_phase_polynomial_gaussian_integral c hc
  let H0 : ℝ := Real.cosh (101 / 100 : ℝ)
  let Aw : ℝ := C4 * (C3 + 1)
  let As : ℝ := C4 * C3 * H0
  have hH0 : 0 < H0 := Real.cosh_pos _
  have hAw : 0 < Aw := mul_pos hC4 (by linarith only [hC3])
  have hAs : 0 < As := mul_pos (mul_pos hC4 hC3) hH0
  let C : ℝ := 8 + Aw * M + As * M
  have hC8 : 8 ≤ C := by
    dsimp only [C]
    linarith only [mul_pos hAw hM, mul_pos hAs hM]
  have hCAw : Aw * M ≤ C := by
    dsimp only [C]
    linarith only [mul_pos hAs hM]
  have hCAs : As * M ≤ C := by
    dsimp only [C]
    linarith only [mul_pos hAw hM]
  refine ⟨C, max K3 K4, lt_of_lt_of_le (by norm_num) hC8,
    hK3.trans (le_max_left _ _), ?_⟩
  intro p i hp FP UP cost
  have hk3 : K3 ≤ K p := (le_max_left _ _).trans hp
  have hk4 : K4 ≤ K p := (le_max_right _ _).trans hp
  have hk1 : 1 ≤ K p := hK4.trans hk4
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hd : 0 < p.delta := p.delta_pos
  have hw : 0 < w p := by
    unfold w
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hn hd))
  have hw2 : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
    unfold w
    rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg hn.le hd.le)]
  have hwidth : 1 / w p ^ 2 = (p.N : ℝ) * p.delta := by rw [hw2, one_div_one_div]
  obtain ⟨hq0, _⟩ := q_nonneg_and_le_two_div_N p
  obtain ⟨hwell, hsaddle⟩ := hphase p hk3
  let P : ℝ → ℝ → ℝ := fun t x =>
    p.delta ^ 3 * |x - t| ^ 4 +
      q p * p.delta ^ 2 * Real.sqrt p.delta * |x - t| ^ 3 +
      q p ^ 2 * p.delta ^ 2 * |x - t| ^ 2 +
      (Real.sqrt p.delta / (p.N : ℝ) ^ 3) * |x - t|
  let G : ℝ → ℝ → ℝ := fun t x => Real.exp (-c * (x - t) ^ 2 / w p ^ 2)
  have hP (t x : ℝ) : 0 ≤ P t x := by dsimp only [P]; positivity
  have hG (t x : ℝ) : 0 < G t x := Real.exp_pos _
  have hpoly (t x : ℝ) :
      p.delta ^ 3 * |x - t| ^ 4 +
        q p * p.delta ^ 2 * Real.sqrt p.delta * |x - t| ^ 3 +
        q p ^ 2 * p.delta ^ 2 * (x - t) ^ 2 +
        (1 / (p.N : ℝ) ^ 3) * Real.sqrt p.delta * |x - t| = P t x := by
    dsimp only [P]
    rw [sq_abs]
    ring
  have hmom (t : ℝ) : Integrable (fun x => P t x * G t x) ∧
      (p.N : ℝ) * (∫ x : ℝ, P t x * G t x) ≤ M * w p / (p.N : ℝ) :=
    hmoment p t
  have hfinish (f : ℝ → ℝ) (a b D : ℝ) (hD : 0 ≤ D) (hDM : D * M ≤ C)
      (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (t : ℝ)
      (hfg : ∀ x ∈ Icc a b, f x ≤ (D * (p.N : ℝ)) * (P t x * G t x)) :
      (∫ x in a..b, f x) ≤ C * w p / (p.N : ℝ) := by
    calc
      _ ≤ (D * (p.N : ℝ)) * (∫ x : ℝ, P t x * G t x) :=
        comparison_interval_integral f (fun x => P t x * G t x) a b (D * (p.N : ℝ))
          hab (mul_nonneg hD hn.le) hf (hmom t).1
          (fun x => mul_nonneg (hP t x) (hG t x).le) hfg
      _ = D * ((p.N : ℝ) * (∫ x : ℝ, P t x * G t x)) := by ring
      _ ≤ D * (M * w p / (p.N : ℝ)) := mul_le_mul_of_nonneg_left (hmom t).2 hD
      _ = (D * M) * w p / (p.N : ℝ) := by ring
      _ ≤ C * w p / (p.N : ℝ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDM hw.le) hn.le
  have hFPeven : FP (-s p) = FP (s p) := CurieWeiss.entropyPotential_even (beta p) (s p)
  have hUPeven : UP (-s p) = UP (s p) := CurieWeiss.exactAdjustedPotential_even p.N (beta p) (s p)
  have hFPzero : FP 0 = 0 := CurieWeiss.entropyPotential_zero (beta p)
  have hUPzero : UP 0 = 0 := by
    simp only [UP, CurieWeiss.adjustedPotential, CurieWeiss.exactPotential_zero,
      mul_zero, Real.cosh_zero, Real.log_one, zero_div, sub_zero]
  refine ⟨centered_phase_cost_identity p,
    (centered_phase_cost_le_eight_div_N p).trans
      (div_le_div_of_nonneg_right hC8 hn.le), ?_, ?_⟩
  · let a : ℝ := -s p - Real.sqrt p.delta / 4
    let b : ℝ := -s p + Real.sqrt p.delta / 4
    let f : ℝ → ℝ := fun x =>
      |Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) -
        Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))|
    have hab : a ≤ b := by dsimp only [a, b]; linarith only [Real.sqrt_nonneg p.delta]
    have hf : IntervalIntegrable f volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro x hx
      have hxy := (comparison_well_window p x hx).1
      obtain ⟨hF, hU⟩ := comparison_potential_continuity p x
        ⟨hxy.1, hxy.2.trans (by norm_num)⟩
      change ContinuousAt FP x at hF
      change ContinuousAt UP x at hU
      have hNconst : ContinuousAt (fun _ : ℝ => (p.N : ℝ)) x := continuousAt_const
      have hUsconst : ContinuousAt (fun _ : ℝ => UP (s p)) x := continuousAt_const
      have hFsconst : ContinuousAt (fun _ : ℝ => FP (s p)) x := continuousAt_const
      have hUarg : ContinuousAt (fun y : ℝ => -((p.N : ℝ) * (UP y - UP (s p)))) x :=
        (hNconst.mul (hU.sub hUsconst)).neg
      have hFarg : ContinuousAt (fun y : ℝ => -((p.N : ℝ) * (FP y - FP (s p)))) x :=
        (hNconst.mul (hF.sub hFsconst)).neg
      have hEU : ContinuousAt (fun y => Real.exp (-((p.N : ℝ) * (UP y - UP (s p))))) x :=
        Real.continuous_exp.continuousAt.comp' hUarg
      have hEF : ContinuousAt (fun y => Real.exp (-((p.N : ℝ) * (FP y - FP (s p))))) x :=
        Real.continuous_exp.continuousAt.comp' hFarg
      exact (hEU.sub hEF).abs.continuousWithinAt
    apply hfinish f a b Aw hAw.le hCAw hab hf (-s p)
    intro x hx
    obtain ⟨hxy, hxwindow⟩ := comparison_well_window p x hx
    have h13 := hcompare p hk4 i x (-s p) (Or.inl ⟨rfl, hxwindow⟩)
    rw [hpoly] at h13
    change |(UP x - UP (-s p)) - (FP x - FP (-s p))| ≤ C4 * P (-s p) x at h13
    rw [hUPeven, hFPeven] at h13
    have hdifference :
        |(-((p.N : ℝ) * (UP x - UP (s p)))) -
          (-((p.N : ℝ) * (FP x - FP (s p))))| ≤
        (p.N : ℝ) * C4 * P (-s p) x := by
      have he : (-((p.N : ℝ) * (UP x - UP (s p)))) -
          (-((p.N : ℝ) * (FP x - FP (s p)))) =
          -(p.N : ℝ) * ((UP x - UP (s p)) - (FP x - FP (s p))) := by ring
      rw [he, abs_mul, abs_neg, abs_of_pos hn]
      exact (mul_le_mul_of_nonneg_left h13 hn.le).trans_eq (by ring)
    have hphaseF := (hwell x hxy.1.le hxy.2.le).2.1
    change c * p.delta * (x + s p) ^ 2 ≤ FP x - FP (s p) at hphaseF
    have hEF : Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) ≤ G (-s p) x := by
      apply Real.exp_le_exp.mpr
      rw [sub_neg_eq_add, div_eq_mul_one_div, hwidth]
      nlinarith only [mul_le_mul_of_nonneg_left hphaseF hn.le]
    have hEU : Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) ≤ C3 * G (-s p) x := by
      simpa only [UP, beta, G, sub_neg_eq_add] using (hwell x hxy.1.le hxy.2.le).2.2
    have hsum : Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) +
        Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) ≤ (C3 + 1) * G (-s p) x := by
      have H := add_le_add hEU hEF
      nlinarith only [H]
    have hp0 := hP (-s p) x
    calc
      f x ≤ _ := exp_difference_le_abs_difference _ _
      _ ≤ ((p.N : ℝ) * C4 * P (-s p) x) * ((C3 + 1) * G (-s p) x) :=
        mul_le_mul hdifference hsum (by positivity) (by positivity)
      _ = (Aw * (p.N : ℝ)) * (P (-s p) x * G (-s p) x) := by dsimp only [Aw]; ring
  · let f : ℝ → ℝ := fun x => Real.cosh (beta p * x) *
      |Real.exp ((p.N : ℝ) * UP x) - Real.exp ((p.N : ℝ) * FP x)|
    have hab : position p i.val ≤ 0 := (initial_position_neg p i hk1).le
    have hf : IntervalIntegrable f volume (position p i.val) 0 := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro x hx
      have hxsmall := (centered_source_endpoints p i hk1 x 0 (Or.inr ⟨rfl, hx.1, hx.2⟩)).2
      have hr0 := Real.sqrt_nonneg p.delta
      have hr2 := Real.sq_sqrt hd.le
      have hrsmall : Real.sqrt p.delta ≤ 1 / 10 := by nlinarith only [hr0, hr2, p.delta_le]
      have hxabs := abs_le.mp hxsmall
      have hxy : x ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith only [hxabs.1, hxabs.2, hrsmall]
      obtain ⟨hF, hU⟩ := comparison_potential_continuity p x hxy
      change ContinuousAt FP x at hF
      change ContinuousAt UP x at hU
      have hNconst : ContinuousAt (fun _ : ℝ => (p.N : ℝ)) x := continuousAt_const
      have hUarg : ContinuousAt (fun y : ℝ => (p.N : ℝ) * UP y) x := hNconst.mul hU
      have hFarg : ContinuousAt (fun y : ℝ => (p.N : ℝ) * FP y) x := hNconst.mul hF
      have hEU : ContinuousAt (fun y => Real.exp ((p.N : ℝ) * UP y)) x :=
        Real.continuous_exp.continuousAt.comp' hUarg
      have hEF : ContinuousAt (fun y => Real.exp ((p.N : ℝ) * FP y)) x :=
        Real.continuous_exp.continuousAt.comp' hFarg
      have hH : ContinuousAt (fun y : ℝ => Real.cosh (beta p * y)) x :=
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt
      exact (hH.mul (hEU.sub hEF).abs).continuousWithinAt
    apply hfinish f (position p i.val) 0 As hAs.le hCAs hab hf 0
    intro x hx
    have h13 := hcompare p hk4 i x 0 (Or.inr ⟨rfl, hx.1, hx.2⟩)
    rw [hpoly] at h13
    change |(UP x - UP 0) - (FP x - FP 0)| ≤ C4 * P 0 x at h13
    rw [hUPzero, hFPzero, sub_zero, sub_zero] at h13
    have hdifference : |(p.N : ℝ) * UP x - (p.N : ℝ) * FP x| ≤
        (p.N : ℝ) * C4 * P 0 x := by
      rw [← mul_sub, abs_mul, abs_of_pos hn]
      exact (mul_le_mul_of_nonneg_left h13 hn.le).trans_eq (by ring)
    have hsum : Real.exp ((p.N : ℝ) * UP x) + Real.exp ((p.N : ℝ) * FP x) ≤
        C3 * G 0 x := by
      simpa only [FP, UP, beta, G, sub_zero, add_comm] using hsaddle i x hx.1 hx.2
    have hβ : 0 < beta p := by dsimp only [beta]; linarith only [hd]
    have hxabs : |x| ≤ 1 := abs_le.mpr
      ⟨(position_bounds p i.val).1.trans hx.1, hx.2.trans (by norm_num)⟩
    have hH : Real.cosh (beta p * x) ≤ H0 := by
      apply Real.cosh_le_cosh.2
      rw [abs_mul, abs_of_pos hβ, abs_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
      have H := mul_le_mul_of_nonneg_left hxabs hβ.le
      dsimp only [beta] at H
      change (1 + p.delta) * |x| ≤ (101 / 100 : ℝ)
      nlinarith only [H, p.delta_le]
    have hp0 := hP 0 x
    have hgap : |Real.exp ((p.N : ℝ) * UP x) - Real.exp ((p.N : ℝ) * FP x)| ≤
        ((p.N : ℝ) * C4 * P 0 x) * (C3 * G 0 x) := by
      exact (exp_difference_le_abs_difference _ _).trans
        (mul_le_mul hdifference hsum (by positivity) (by positivity))
    calc
      f x ≤ H0 * (((p.N : ℝ) * C4 * P 0 x) * (C3 * G 0 x)) :=
        mul_le_mul hH hgap (abs_nonneg _) hH0.le
      _ = (As * (p.N : ℝ)) * (P 0 x * G 0 x) := by dsimp only [As]; ring


/-- Exact actual finite-N amplitude matching, before any local error bound.
The thermodynamic slope and the finite-size q are retained without approximation. -/
theorem exact_amplitude_cosh_identity (p : Parameters) (x : ℝ)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x) =
      Real.sqrt (1 - x ^ 2) * (1 + q p) *
        (Real.cosh (CurieWeiss.thermodynamicSlope (beta p) x) +
          q p * CurieWeiss.localTanh (beta p) x *
            Real.sinh (CurieWeiss.thermodynamicSlope (beta p) x)) /
        (1 - q p ^ 2 * CurieWeiss.localTanh (beta p) x ^ 2) := by
  let t : ℝ := CurieWeiss.localTanh (beta p) x
  let f : ℝ := CurieWeiss.thermodynamicSlope (beta p) x
  let b : ℝ := Real.sqrt (1 - x ^ 2)
  let H : ℝ := Real.cosh (beta p * x)
  have hrad : 0 < 1 - x ^ 2 := by
    have hp : 0 < 1 + x := by linarith only [hx.1]
    have hm : 0 < 1 - x := by linarith only [hx.2]
    nlinarith only [mul_pos hp hm]
  have hb : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hrad
  have hH : 0 < Real.cosh (beta p * x) := Real.cosh_pos _
  obtain ⟨hd1, hd2⟩ := CurieWeiss.finite_factor_denominators_pos p.N (beta p) x
  change 0 < 1 - q p * t ^ 2 at hd1
  change 0 < 1 - q p ^ 2 * t ^ 2 at hd2
  have ha : CurieWeiss.exactAmplitude p.N (beta p) x =
      (1 + q p) * ((1 - x * t) + q p * t * (x - t)) /
        (1 - q p ^ 2 * t ^ 2) := by
    rw [CurieWeiss.exactAmplitude_factorization p.N (beta p) x p.N_pos]
    change ((1 + q p) * (1 - q p * t ^ 2) / (1 - q p ^ 2 * t ^ 2)) *
      (1 - x * ((1 - q p) * t / (1 - q p * t ^ 2))) = _
    field_simp [hd1.ne', hd2.ne'] <;> ring
  have hcosh : b * Real.cosh f = (1 - x * t) * H := by
    dsimp only [b, f, t, H, CurieWeiss.thermodynamicSlope, CurieWeiss.localTanh]
    rw [Real.cosh_sub, Real.cosh_artanh hx, Real.sinh_artanh hx,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hb.ne', hH.ne'] <;> ring
  have hsinh : b * Real.sinh f = (x - t) * H := by
    dsimp only [b, f, t, H, CurieWeiss.thermodynamicSlope, CurieWeiss.localTanh]
    rw [Real.sinh_sub, Real.sinh_artanh hx, Real.cosh_artanh hx,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hb.ne', hH.ne'] <;> ring
  have hnum : b * (1 + q p) * (Real.cosh f + q p * t * Real.sinh f) =
      (1 + q p) * ((1 - x * t) + q p * t * (x - t)) * H := by
    calc
      _ = (1 + q p) * (b * Real.cosh f + q p * t * (b * Real.sinh f)) := by ring
      _ = _ := by rw [hcosh, hsinh]; ring
  change CurieWeiss.exactAmplitude p.N (beta p) x * H =
    b * (1 + q p) * (Real.cosh f + q p * t * Real.sinh f) /
      (1 - q p ^ 2 * t ^ 2)
  rw [ha, hnum]
  ring


private theorem cosh_quadratic_remainder (f : ℝ) (hf : |f| ≤ 1) :
    Real.cosh f - 1 ≤ f ^ 2 ∧ Real.cosh f ≤ 2 ∧ |Real.sinh f| ≤ Real.cosh f := by
  have hp := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hf)
  have hm := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |-f| ≤ 1 by simpa only [abs_neg] using hf))
  have hc : Real.cosh f - 1 ≤ f ^ 2 := by
    rw [Real.cosh_eq]
    nlinarith only [hp, hm]
  have hf2 : f ^ 2 ≤ 1 := by
    have H := (sq_le_sq₀ (abs_nonneg f) zero_le_one).2 hf
    simpa only [sq_abs, one_pow] using H
  refine ⟨hc, by linarith only [hc, hf2], abs_le.mpr ⟨?_, (Real.sinh_lt_cosh f).le⟩⟩
  have H := (Real.sinh_lt_cosh (-f)).le
  rw [Real.sinh_neg, Real.cosh_neg] at H
  linarith only [H]

private theorem inverse_amplitude_ratio_error (b Q t f : ℝ)
    (hb : (1 / 2 : ℝ) ≤ b) (hQ0 : 0 ≤ Q) (hQhalf : Q ≤ 1 / 2)
    (ht : |t| ≤ 1) (hf : |f| ≤ 1) :
    |(1 - Q ^ 2 * t ^ 2) /
        (b * ((1 + Q) * (Real.cosh f + Q * t * Real.sinh f))) - b⁻¹| ≤
      4 * f ^ 2 + 24 * Q := by
  let ch : ℝ := Real.cosh f
  let sh : ℝ := Real.sinh f
  let L : ℝ := (1 + Q) * (ch + Q * t * sh)
  let d : ℝ := 1 - Q ^ 2 * t ^ 2
  obtain ⟨hcherr, hch2, hsh⟩ := cosh_quadratic_remainder f hf
  have hch1 : 1 ≤ ch := Real.one_le_cosh f
  have hch0 : 0 ≤ ch := (Real.cosh_pos f).le
  have hsh2 : |sh| ≤ 2 := hsh.trans hch2
  have hts : |t * sh| ≤ ch := by
    rw [abs_mul]
    exact (mul_le_mul ht hsh (abs_nonneg sh) zero_le_one).trans_eq (one_mul ch)
  have hinner : (1 / 2 : ℝ) ≤ ch + Q * t * sh := by
    have H := mul_le_mul_of_nonneg_left (abs_le.mp hts).1 hQ0
    have Hhalf := mul_le_mul_of_nonneg_right hQhalf hch0
    nlinarith only [H, Hhalf, hch1]
  have hL : (1 / 2 : ℝ) ≤ L := by
    have H := mul_nonneg hQ0 (lt_of_lt_of_le (by norm_num) hinner).le
    dsimp only [L]
    nlinarith only [H, hinner]
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hbL : (1 / 4 : ℝ) ≤ b * L := by
    have H := mul_le_mul hb hL (by norm_num : (0 : ℝ) ≤ 1 / 2) hbpos.le
    norm_num at H
    exact H
  have hbLpos : 0 < b * L := mul_pos hbpos hLpos
  have ht2 : t ^ 2 ≤ 1 := by
    have H := (sq_le_sq₀ (abs_nonneg t) zero_le_one).2 ht
    simpa only [sq_abs, one_pow] using H
  have hQ1 : Q ≤ 1 := hQhalf.trans (by norm_num)
  have hQsq : Q ^ 2 ≤ Q := by
    nlinarith only [mul_nonneg hQ0 (sub_nonneg.mpr hQ1)]
  have hqt2 : Q ^ 2 * t ^ 2 ≤ Q :=
    (mul_le_mul_of_nonneg_left ht2 (sq_nonneg Q)).trans
      (by simpa only [mul_one] using hQsq)
  have hA : |ch - 1| ≤ f ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hch1)]
    exact hcherr
  have hB : |Q * ch| ≤ 2 * Q := by
    rw [abs_mul, abs_of_nonneg hQ0, abs_of_nonneg hch0]
    have H := mul_le_mul_of_nonneg_left hch2 hQ0
    nlinarith only [H]
  have hC : |Q * (1 + Q) * t * sh| ≤ 3 * Q := by
    have Hts : |t| * |sh| ≤ 2 := by
      exact (mul_le_mul ht hsh2 (abs_nonneg sh) zero_le_one).trans_eq (by ring)
    have Hq : 1 + Q ≤ 3 / 2 := by linarith only [hQhalf]
    have Hq0 : 0 ≤ 1 + Q := by linarith only [hQ0]
    calc
      _ = (Q * (1 + Q)) * (|t| * |sh|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hQ0, abs_of_nonneg Hq0]
        ring
      _ ≤ (Q * (3 / 2)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Hq hQ0) Hts
          (mul_nonneg (abs_nonneg t) (abs_nonneg sh)) (by positivity)
      _ = _ := by ring
  have hD : |Q ^ 2 * t ^ 2| ≤ Q := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg Q) (sq_nonneg t))]
    exact hqt2
  have he : d - L = -(ch - 1) - Q * ch - Q * (1 + Q) * t * sh - Q ^ 2 * t ^ 2 := by
    dsimp only [d, L]
    ring
  have hnum : |d - L| ≤ f ^ 2 + 6 * Q := by
    rw [he]
    calc
      _ ≤ |-(ch - 1) - Q * ch - Q * (1 + Q) * t * sh| + |Q ^ 2 * t ^ 2| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le
          (-(ch - 1) - Q * ch - Q * (1 + Q) * t * sh) (Q ^ 2 * t ^ 2)
      _ ≤ (|-(ch - 1) - Q * ch| + |Q * (1 + Q) * t * sh|) + |Q ^ 2 * t ^ 2| := by
        apply add_le_add _ le_rfl
        simpa only [Real.norm_eq_abs] using norm_sub_le (-(ch - 1) - Q * ch)
          (Q * (1 + Q) * t * sh)
      _ ≤ ((|-(ch - 1)| + |Q * ch|) + |Q * (1 + Q) * t * sh|) + |Q ^ 2 * t ^ 2| := by
        apply add_le_add _ le_rfl
        apply add_le_add _ le_rfl
        simpa only [Real.norm_eq_abs] using norm_sub_le (-(ch - 1)) (Q * ch)
      _ ≤ f ^ 2 + 2 * Q + 3 * Q + Q := by
        rw [abs_neg]
        exact add_le_add (add_le_add (add_le_add hA hB) hC) hD
      _ = _ := by ring
  change |d / (b * L) - b⁻¹| ≤ _
  have hquot : d / (b * L) - b⁻¹ = (d - L) / (b * L) := by
    field_simp [hbpos.ne', hLpos.ne'] <;> ring
  rw [hquot, abs_div, abs_of_pos hbLpos]
  apply (div_le_iff₀ hbLpos).2
  have H := mul_le_mul_of_nonneg_left hbL
    (show 0 ≤ 4 * f ^ 2 + 24 * Q by positivity)
  nlinarith only [hnum, H]

/-- Actual source well-amplitude error (6), with the thermodynamic slope
absorbed at its proved quadratic distance scale and the literal finite q. -/
theorem inverse_amplitude_well_error :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, 1 ≤ K p → ∀ x : ℝ,
      |x + s p| ≤ Real.sqrt p.delta / 4 →
      |(CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ -
          (Real.sqrt (1 - x ^ 2))⁻¹| ≤
        C * (1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2) := by
  refine ⟨256, by norm_num, ?_⟩
  intro p hK x hx
  have hd : 0 < p.delta := p.delta_pos
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hr0 := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt hd.le
  have hs := s_mem_Ioo p
  have hs2 := (s_bounds p).2
  have hsb : s p ≤ (7 / 4 : ℝ) * Real.sqrt p.delta := by
    nlinarith only [hr0, hr2, hs.1, hs2]
  have hrsmall : Real.sqrt p.delta ≤ 1 / 10 := by nlinarith only [hr0, hr2, p.delta_le]
  have hxa := abs_le.mp hx
  have hxb : |x| ≤ 2 * Real.sqrt p.delta := by
    apply abs_le.mpr
    constructor <;> linarith only [hxa.1, hxa.2, hsb, hs.1, hr0]
  have hxhalf : |x| ≤ 1 / 2 := hxb.trans (by linarith only [hrsmall])
  have hxi : x ∈ Ioo (-1 : ℝ) 1 := by
    have H := abs_le.mp hxhalf
    constructor <;> linarith only [H.1, H.2]
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have H := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hxhalf
    rw [sq_abs] at H
    nlinarith only [H]
  have hrad : 0 ≤ 1 - x ^ 2 := by linarith only [hx2]
  have hb0 := Real.sqrt_nonneg (1 - x ^ 2)
  have hb2 := Real.sq_sqrt hrad
  have hbhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - x ^ 2) := by
    nlinarith only [hb0, hb2, hx2]
  have hcenter : |-s p| ≤ 2 * Real.sqrt p.delta := by
    rw [abs_neg, abs_of_pos hs.1]
    linarith only [hsb, hr0]
  have hfbound := centered_thermodynamicSlope_lipschitz p (-s p) x hcenter hxb
  rw [centered_thermodynamicSlope_zero p (-s p) (Or.inl rfl), sub_zero,
    sub_neg_eq_add] at hfbound
  have hf : |CurieWeiss.thermodynamicSlope (beta p) x| ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hx (show 0 ≤ 6 * p.delta by positivity)
    have Hd := mul_le_mul p.delta_le hrsmall hr0 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    change |CurieWeiss.thermodynamicSlope (1 + p.delta) x| ≤ 1
    nlinarith only [hfbound, H, Hd]
  have hf2 : CurieWeiss.thermodynamicSlope (beta p) x ^ 2 ≤
      36 * p.delta ^ 2 * |x + s p| ^ 2 := by
    have H := pow_le_pow_left₀ (abs_nonneg (CurieWeiss.thermodynamicSlope (1 + p.delta) x)) hfbound 2
    rw [sq_abs] at H
    change CurieWeiss.thermodynamicSlope (1 + p.delta) x ^ 2 ≤ _
    nlinarith only [H]
  obtain ⟨hq0, hqN⟩ := q_nonneg_and_le_two_div_N p
  have hinv : 1 / (p.N : ℝ) ≤ p.delta ^ 2 := by
    apply (div_le_iff₀ hn).2
    simpa only [K, mul_comm] using hK
  have hqδ : q p ≤ 2 * p.delta ^ 2 := by
    calc
      _ ≤ 2 / (p.N : ℝ) := hqN
      _ = 2 * (1 / (p.N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hd2 := pow_le_pow_left₀ hd.le p.delta_le 2
  have hqhalf : q p ≤ 1 / 2 := by nlinarith only [hqδ, hd2]
  have ht : |CurieWeiss.localTanh (beta p) x| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hratio := inverse_amplitude_ratio_error (Real.sqrt (1 - x ^ 2)) (q p)
    (CurieWeiss.localTanh (beta p) x) (CurieWeiss.thermodynamicSlope (beta p) x)
    hbhalf hq0 hqhalf ht hf
  have hidentity := exact_amplitude_cosh_identity p x hxi
  have hinverse :
      (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ =
      (1 - q p ^ 2 * CurieWeiss.localTanh (beta p) x ^ 2) /
        (Real.sqrt (1 - x ^ 2) * ((1 + q p) *
          (Real.cosh (CurieWeiss.thermodynamicSlope (beta p) x) +
            q p * CurieWeiss.localTanh (beta p) x *
              Real.sinh (CurieWeiss.thermodynamicSlope (beta p) x)))) := by
    rw [hidentity, inv_div]
    congr 1
    ring
  rw [hinverse]
  calc
    _ ≤ 4 * CurieWeiss.thermodynamicSlope (beta p) x ^ 2 + 24 * q p := hratio
    _ ≤ 256 * (1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2) := by
      have H0 : 0 ≤ p.delta ^ 2 * |x + s p| ^ 2 := by positivity
      have HN : 0 ≤ 1 / (p.N : ℝ) := (one_div_pos.mpr hn).le
      simp only [div_eq_mul_inv, one_mul] at hqN HN ⊢
      nlinarith only [hf2, hqN, H0, HN]

/-- The actual well-amplitude error, integrated against the centered adjusted
potential, has size Cw/N uniformly in the original Parameters carrier. -/
theorem integrated_inverse_amplitude_well_error :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧ ∀ p : Parameters, K0 ≤ K p →
      let UP : ℝ → ℝ := CurieWeiss.adjustedPotential p.N (beta p)
        (CurieWeiss.exactPotential p.N (beta p))
      (∫ x in (-s p - Real.sqrt p.delta / 4)..(-s p + Real.sqrt p.delta / 4),
        |(CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ -
          (Real.sqrt (1 - x ^ 2))⁻¹| *
        Real.exp (-((p.N : ℝ) * (UP x - UP (s p))))) ≤ C * w p / (p.N : ℝ) := by
  obtain ⟨Ca, hCa, hamp⟩ := inverse_amplitude_well_error
  obtain ⟨c, hc, C3, hC3, K3, hK3, hphase⟩ := uniform_phase_localization
  obtain ⟨M, hM, hmoment⟩ := gaussian_moments_upto_four c hc
  refine ⟨2 * Ca * C3 * M, K3, by positivity, hK3, ?_⟩
  intro p hK UP
  have hk1 : 1 ≤ K p := hK3.trans hK
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hd : 0 < p.delta := p.delta_pos
  have hd1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hw : 0 < w p := by
    unfold w
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hn hd))
  have hw2 : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
    unfold w
    rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg hn.le hd.le)]
  have hscale : p.delta ^ 2 * w p ^ 3 = p.delta * w p / (p.N : ℝ) := by
    calc
      _ = p.delta ^ 2 * w p * w p ^ 2 := by ring
      _ = p.delta ^ 2 * w p * (1 / ((p.N : ℝ) * p.delta)) := by rw [hw2]
      _ = _ := by field_simp [hd.ne', hn.ne'] <;> ring
  have hscale_le : p.delta ^ 2 * w p ^ 3 ≤ w p / (p.N : ℝ) := by
    rw [hscale]
    calc
      _ = p.delta * (w p / (p.N : ℝ)) := by ring
      _ ≤ 1 * (w p / (p.N : ℝ)) :=
        mul_le_mul_of_nonneg_right hd1 (div_nonneg hw.le hn.le)
      _ = _ := one_mul _
  let G : ℝ → ℝ := fun x => Real.exp (-c * (x + s p) ^ 2 / w p ^ 2)
  let kernel : ℝ → ℝ := fun x =>
    (1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2) * G x
  obtain ⟨hi0, hb0⟩ := hmoment (-s p) (w p) hw 0 (by norm_num)
  simp only [pow_zero, one_mul, Nat.zero_add, pow_one, sub_neg_eq_add] at hi0 hb0
  change Integrable G at hi0
  change (∫ x : ℝ, G x) ≤ M * w p at hb0
  obtain ⟨hi2, hb2⟩ := hmoment (-s p) (w p) hw 2 (by norm_num)
  simp only [sub_neg_eq_add] at hi2 hb2
  norm_num only [Nat.reduceAdd] at hb2
  change Integrable (fun x => |x + s p| ^ 2 * G x) at hi2
  change (∫ x : ℝ, |x + s p| ^ 2 * G x) ≤ M * w p ^ 3 at hb2
  have hiconst : Integrable (fun x => (1 / (p.N : ℝ)) * G x) :=
    hi0.const_mul (1 / (p.N : ℝ))
  have hiquad : Integrable (fun x => p.delta ^ 2 * (|x + s p| ^ 2 * G x)) :=
    hi2.const_mul (p.delta ^ 2)
  have hkerfun : kernel = (fun x => (1 / (p.N : ℝ)) * G x +
      p.delta ^ 2 * (|x + s p| ^ 2 * G x)) := by
    funext x
    dsimp only [kernel]
    ring
  have hkernel : Integrable kernel := by
    rw [hkerfun]
    exact hiconst.add hiquad
  have hkernel0 (x : ℝ) : 0 ≤ kernel x := by
    dsimp only [kernel, G]
    positivity
  have hwhole : (∫ x : ℝ, kernel x) ≤ 2 * M * w p / (p.N : ℝ) := by
    rw [hkerfun, integral_add hiconst hiquad, integral_const_mul, integral_const_mul]
    calc
      _ ≤ (1 / (p.N : ℝ)) * (M * w p) + p.delta ^ 2 * (M * w p ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hb0 (one_div_pos.mpr hn).le)
          (mul_le_mul_of_nonneg_left hb2 (sq_nonneg p.delta))
      _ = M * (w p / (p.N : ℝ) + p.delta ^ 2 * w p ^ 3) := by ring
      _ ≤ M * (w p / (p.N : ℝ) + w p / (p.N : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hscale_le) hM.le
      _ = _ := by ring
  let lo : ℝ := -s p - Real.sqrt p.delta / 4
  let hi : ℝ := -s p + Real.sqrt p.delta / 4
  let f : ℝ → ℝ := fun x =>
    |(CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ -
      (Real.sqrt (1 - x ^ 2))⁻¹| *
      Real.exp (-((p.N : ℝ) * (UP x - UP (s p))))
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; linarith only [Real.sqrt_nonneg p.delta]
  have hf : IntervalIntegrable f volume lo hi := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlohi
    intro x hx
    have hxy := (comparison_well_window p x hx).1
    have hxi : x ∈ Ioo (-1 : ℝ) 1 := ⟨hxy.1, hxy.2.trans (by norm_num)⟩
    have hrad : 0 < 1 - x ^ 2 := by
      have hp : 0 < 1 + x := by linarith only [hxi.1]
      have hm : 0 < 1 - x := by linarith only [hxi.2]
      nlinarith only [mul_pos hp hm]
    have hradcont : ContinuousAt (fun y : ℝ => 1 - y ^ 2) x :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x).sub (continuousAt_id.pow 2)
    have hbinv : ContinuousAt (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) x :=
      hradcont.sqrt.inv₀ (Real.sqrt_pos.mpr hrad).ne'
    have hH : ContinuousAt (fun y : ℝ => Real.cosh (beta p * y)) x :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt
    have ha : ContinuousAt (fun y : ℝ =>
        CurieWeiss.exactAmplitude p.N (beta p) y * Real.cosh (beta p * y)) x :=
      (CurieWeiss.continuous_exactAmplitude p.N (beta p)).continuousAt.mul hH
    have hapos : 0 < CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x) :=
      mul_pos (CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hxi.1.le hxi.2.le)
        (Real.cosh_pos _)
    have hainv : ContinuousAt (fun y : ℝ =>
        (CurieWeiss.exactAmplitude p.N (beta p) y * Real.cosh (beta p * y))⁻¹) x :=
      ha.inv₀ hapos.ne'
    have hU := (comparison_potential_continuity p x hxi).2
    change ContinuousAt UP x at hU
    have hNconst : ContinuousAt (fun _ : ℝ => (p.N : ℝ)) x := continuousAt_const
    have hUsconst : ContinuousAt (fun _ : ℝ => UP (s p)) x := continuousAt_const
    have hUarg : ContinuousAt (fun y : ℝ => -((p.N : ℝ) * (UP y - UP (s p)))) x :=
      (hNconst.mul (hU.sub hUsconst)).neg
    have hEU : ContinuousAt (fun y => Real.exp (-((p.N : ℝ) * (UP y - UP (s p))))) x :=
      Real.continuous_exp.continuousAt.comp' hUarg
    exact ((hainv.sub hbinv).abs.mul hEU).continuousWithinAt
  have hpoint (x : ℝ) (hx : x ∈ Icc lo hi) : f x ≤ (Ca * C3) * kernel x := by
    obtain ⟨hxy, hxwindow⟩ := comparison_well_window p x hx
    have hA := hamp p hk1 x hxwindow
    have hU := (hphase p hK).1 x hxy.1.le hxy.2.le
    have hEU : Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) ≤ C3 * G x := by
      simpa only [UP, beta, G] using hU.2.2
    have hp0 : 0 ≤ 1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2 := by positivity
    calc
      f x ≤ (Ca * (1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2)) * (C3 * G x) :=
        mul_le_mul hA hEU (Real.exp_pos _).le (mul_nonneg hCa.le hp0)
      _ = (Ca * C3) * kernel x := by dsimp only [kernel]; ring
  calc
    _ ≤ (Ca * C3) * (∫ x : ℝ, kernel x) :=
      comparison_interval_integral f kernel lo hi (Ca * C3) hlohi
        (mul_nonneg hCa.le hC3.le) hf hkernel hkernel0 hpoint
    _ ≤ (Ca * C3) * (2 * M * w p / (p.N : ℝ)) :=
      mul_le_mul_of_nonneg_left hwhole (mul_nonneg hCa.le hC3.le)
    _ = _ := by ring

/-- Uniform ellipticity of the actual finite-N diffusion speed amplitude on
its whole physical domain, including the reflecting endpoint. -/
theorem global_inverse_speed_amplitude_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      0 < (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ ∧
      (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ ≤ C := by
  let a0 : ℝ := 1 - Real.tanh 3
  have ha0 : 0 < a0 := sub_pos.mpr (Real.tanh_lt_one 3)
  refine ⟨1 / a0, div_pos zero_lt_one ha0, ?_⟩
  intro p x hx
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hn1 : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hinv : 0 ≤ 1 / (p.N : ℝ) := (div_pos zero_lt_one hn).le
  have hinv1 : 1 / (p.N : ℝ) ≤ 1 := (div_le_one hn).2 hn1
  have hbeta : 0 < beta p := by dsimp only [beta]; linarith only [p.delta_pos]
  have hbetaup : beta p ≤ 101 / 100 := by dsimp only [beta]; linarith only [p.delta_le]
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have harg (y : ℝ) (hy : |y| ≤ 2) : |beta p * y| ≤ 3 := by
    rw [abs_mul, abs_of_pos hbeta]
    have hm := mul_le_mul_of_nonneg_left hy hbeta.le
    linarith only [hm, hbetaup]
  have hpabs : |x + 1 / (p.N : ℝ)| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hinv]; linarith only [hxabs, hinv1])
  have hmabs : |x - 1 / (p.N : ℝ)| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hinv]; linarith only [hxabs, hinv1])
  have hmono : Monotone Real.tanh :=
    monotone_of_hasDerivAt_nonneg CurieWeiss.hasDerivAt_tanh_exact
      (fun y => sub_nonneg.mpr (Real.tanh_sq_lt_one y).le)
  have hp := hmono (abs_le.mp (harg _ hpabs)).1
  rw [Real.tanh_neg] at hp
  have hm := hmono (abs_le.mp (harg _ hmabs)).2
  have hprodP := mul_le_mul_of_nonneg_left
    (show a0 ≤ 1 + Real.tanh (beta p * (x + 1 / (p.N : ℝ))) by
      dsimp only [a0]; linarith only [hp]) (sub_nonneg.mpr hx.2)
  have hprodM := mul_le_mul_of_nonneg_left
    (show a0 ≤ 1 - Real.tanh (beta p * (x - 1 / (p.N : ℝ))) by
      dsimp only [a0]; linarith only [hm]) (by linarith only [hx.1] : 0 ≤ 1 + x)
  have ha : a0 ≤ CurieWeiss.exactAmplitude p.N (beta p) x := by
    rw [CurieWeiss.exactAmplitude_expansion p.N (beta p) x p.N_pos]
    nlinarith only [hprodP, hprodM]
  have hapos : 0 < CurieWeiss.exactAmplitude p.N (beta p) x := ha0.trans_le ha
  have haH : a0 ≤ CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x) := by
    calc
      a0 ≤ CurieWeiss.exactAmplitude p.N (beta p) x := ha
      _ = CurieWeiss.exactAmplitude p.N (beta p) x * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) hapos.le
  refine ⟨inv_pos.mpr (ha0.trans_le haH), ?_⟩
  simpa only [one_div] using one_div_le_one_div_of_le ha0 haH

private theorem centered_speed_density_continuousOn (p : Parameters) :
    ContinuousOn (fun x : ℝ =>
      (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ *
        Real.exp (-((p.N : ℝ) *
          (CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) x -
            CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) (s p)))))
      (Icc (-1 : ℝ) 1) := by
  let S : Set ℝ := Icc (-1 : ℝ) 1
  let UP : ℝ → ℝ := CurieWeiss.adjustedPotential p.N (beta p)
    (CurieWeiss.exactPotential p.N (beta p))
  have hV : ContinuousOn (CurieWeiss.exactPotential p.N (beta p)) S := by
    have hi : IntervalIntegrable
        (fun y => -CurieWeiss.exactDrift p.N (beta p) y / CurieWeiss.exactAmplitude p.N (beta p) y)
        volume (-1 : ℝ) 1 :=
      (CurieWeiss.continuousOn_exactPotentialSlope p.N (beta p) p.N_pos).intervalIntegrable_of_Icc (by norm_num)
    have hzero : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      norm_num
    unfold CurieWeiss.exactPotential
    simpa only [S, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' hi hzero
  have hL : ContinuousOn (fun x : ℝ => Real.log (Real.cosh (beta p * x))) S := by
    intro x hx
    exact (CurieWeiss.hasDerivAt_log_cosh (beta p) x).continuousAt.continuousWithinAt
  have hUP : ContinuousOn UP S := by
    change ContinuousOn (fun x => CurieWeiss.exactPotential p.N (beta p) x -
      Real.log (Real.cosh (beta p * x)) / (p.N : ℝ)) S
    exact hV.sub (hL.div_const (p.N : ℝ))
  have hH : ContinuousOn (fun x : ℝ => Real.cosh (beta p * x)) S :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn
  have hA : ContinuousOn (fun x : ℝ =>
      CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x)) S :=
    (CurieWeiss.continuous_exactAmplitude p.N (beta p)).continuousOn.mul hH
  have hAinv : ContinuousOn (fun x : ℝ =>
      (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹) S := by
    apply hA.inv₀
    intro x hx
    exact (mul_pos (CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hx.1 hx.2)
      (Real.cosh_pos _)).ne'
  have hN : ContinuousOn (fun _ : ℝ => (p.N : ℝ)) S := continuousOn_const
  have hUs : ContinuousOn (fun _ : ℝ => UP (s p)) S := continuousOn_const
  have hArg : ContinuousOn (fun x : ℝ => -((p.N : ℝ) * (UP x - UP (s p)))) S :=
    (hN.mul (hUP.sub hUs)).neg
  have hE : ContinuousOn (fun x : ℝ => Real.exp (-((p.N : ℝ) * (UP x - UP (s p))))) S :=
    Real.continuous_exp.comp_continuousOn hArg
  exact hAinv.mul hE

/-- The actual centered diffusion well mass outside its source localization
window is exponentially small in K, including the reflecting endpoint. -/
theorem diffusion_centered_well_tail :
    ∃ c C K0 : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ K0 ∧
      ∀ p : Parameters, K0 ≤ K p →
        let UP : ℝ → ℝ := CurieWeiss.adjustedPotential p.N (beta p)
          (CurieWeiss.exactPotential p.N (beta p))
        let T : Set ℝ := Icc (-1 : ℝ) 0 ∩
          {x : ℝ | Real.sqrt p.delta / 8 ≤ |x + s p|}
        let g : ℝ → ℝ := fun x =>
          (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ *
            Real.exp (-((p.N : ℝ) * UP x))
        MeasurableSet T ∧ IntegrableOn g T ∧
          Real.exp ((p.N : ℝ) * UP (s p)) * (∫ x in T, g x) ≤
            C * w p * Real.exp (-c * K p) := by
  obtain ⟨A, hA, hamp⟩ := global_inverse_speed_amplitude_bound
  obtain ⟨c, hc, C3, hC3, K3, hK3, hphase⟩ := uniform_phase_localization
  obtain ⟨M, hM, hmoment⟩ := gaussian_moments_upto_four (c / 2) (by positivity)
  refine ⟨c / 128, A * C3 * M, K3, by positivity,
    mul_pos (mul_pos hA hC3) hM, hK3, ?_⟩
  intro p hK UP T g
  let f : ℝ → ℝ := fun x =>
    (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ *
      Real.exp (-((p.N : ℝ) * (UP x - UP (s p))))
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hd : 0 < p.delta := p.delta_pos
  have hw : 0 < w p := by
    unfold w
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hn hd))
  have hw2 : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
    unfold w
    rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg hn.le hd.le)]
  have hwidth : 1 / w p ^ 2 = (p.N : ℝ) * p.delta := by rw [hw2, one_div_one_div]
  have hT : MeasurableSet T := by
    apply measurableSet_Icc.inter
    exact (isClosed_le continuous_const
      (continuous_id.add continuous_const).abs).measurableSet
  have hsubset : T ⊆ Icc (-1 : ℝ) 0 := fun x hx => hx.1
  have hcont : ContinuousOn f (Icc (-1 : ℝ) 0) := by
    exact (centered_speed_density_continuousOn p).mono
      (fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩)
  have hi : IntervalIntegrable f volume (-1 : ℝ) 0 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont
  have hclosed : IntegrableOn f (Icc (-1 : ℝ) 0) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mp hi
  have hf : IntegrableOn f T := hclosed.mono_set hsubset
  let G : ℝ → ℝ := fun x => Real.exp (-(c / 2) * (x + s p) ^ 2 / w p ^ 2)
  let e : ℝ := Real.exp (-(c / 128) * K p)
  let D : ℝ := A * C3 * e
  have hepos : 0 < e := Real.exp_pos _
  have hD : 0 < D := mul_pos (mul_pos hA hC3) hepos
  obtain ⟨hG, hGbound⟩ := hmoment (-s p) (w p) hw 0 (by norm_num)
  simp only [pow_zero, one_mul, Nat.zero_add, pow_one, sub_neg_eq_add] at hG hGbound
  change Integrable G at hG
  change (∫ x : ℝ, G x) ≤ M * w p at hGbound
  have hpoint (x : ℝ) (hx : x ∈ T) : f x ≤ D * G x := by
    have hxphysical : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.1, hx.1.2.trans (by norm_num)⟩
    have hAmp := (hamp p x hxphysical).2
    have hU := (hphase p hK).1 x hx.1.1 hx.1.2
    have hUbound : Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) ≤
        C3 * Real.exp (-c * (x + s p) ^ 2 / w p ^ 2) := by
      simpa only [UP, beta] using hU.2.2
    have hdist : p.delta ≤ 64 * (x + s p) ^ 2 := by
      have H := pow_le_pow_left₀
        (div_nonneg (Real.sqrt_nonneg p.delta) (by norm_num : (0 : ℝ) ≤ 8)) hx.2 2
      rw [sq_abs] at H
      have Hr := Real.sq_sqrt hd.le
      nlinarith only [H, Hr]
    have hgauss : Real.exp (-c * (x + s p) ^ 2 / w p ^ 2) ≤ e * G x := by
      change Real.exp (-c * (x + s p) ^ 2 / w p ^ 2) ≤
        Real.exp (-(c / 128) * K p) * Real.exp (-(c / 2) * (x + s p) ^ 2 / w p ^ 2)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hrew (a : ℝ) : -a * (x + s p) ^ 2 / w p ^ 2 =
          -a * (x + s p) ^ 2 * ((p.N : ℝ) * p.delta) := by
        rw [div_eq_mul_one_div, hwidth]
      rw [hrew c, hrew (c / 2)]
      dsimp only [K]
      have H := mul_le_mul_of_nonneg_left hdist
        (show 0 ≤ c * (p.N : ℝ) * p.delta by positivity)
      nlinarith only [H]
    have hEU := hUbound.trans (mul_le_mul_of_nonneg_left hgauss hC3.le)
    calc
      f x ≤ A * (C3 * (e * G x)) :=
        mul_le_mul hAmp hEU (Real.exp_pos _).le hA.le
      _ = D * G x := by dsimp only [D]; ring
  have hgfun : g = (fun x => Real.exp (-((p.N : ℝ) * UP (s p))) * f x) := by
    funext x
    dsimp only [g, f]
    have he : Real.exp (-((p.N : ℝ) * UP x)) =
        Real.exp (-((p.N : ℝ) * UP (s p))) *
          Real.exp (-((p.N : ℝ) * (UP x - UP (s p)))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hg : IntegrableOn g T := by
    rw [hgfun]
    exact hf.const_mul _
  have hcenter : Real.exp ((p.N : ℝ) * UP (s p)) * (∫ x in T, g x) = ∫ x in T, f x := by
    rw [hgfun, integral_const_mul, ← mul_assoc, ← Real.exp_add]
    rw [show (p.N : ℝ) * UP (s p) + -((p.N : ℝ) * UP (s p)) = 0 by ring,
      Real.exp_zero, one_mul]
  refine ⟨hT, hg, ?_⟩
  rw [hcenter]
  calc
    _ ≤ ∫ x in T, D * G x :=
      setIntegral_mono_on hf (hG.const_mul D).integrableOn hT hpoint
    _ = D * (∫ x in T, G x) := integral_const_mul D G
    _ ≤ D * (∫ x : ℝ, G x) := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hG (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))) hD.le
    _ ≤ D * (M * w p) := mul_le_mul_of_nonneg_left hGbound hD.le
    _ = (A * C3 * M) * w p * Real.exp (-(c / 128) * K p) := by dsimp only [D, e]; ring

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
