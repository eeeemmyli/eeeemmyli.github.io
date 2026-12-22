module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.PhaseSymmetry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import CurieWeiss.Canonical.Pilot.LocalizationGeometry
import CurieWeiss.Canonical.Pilot.PhaseLocalization
import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison
import CurieWeiss.Canonical.Pilot.GaussianMoments
import CurieWeiss.LatticeQuadrature

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN

/-- A single fixed smooth cutoff at the source radii, with uniform derivative bounds.
The witnesses are chosen before any model parameter or localization scale. -/
theorem actual_profile_fixed_cutoff_exists :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 < C ∧
      ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) := by
  let f : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hdf : ContDiff ℝ ∞ (deriv (f : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp hf).2
  have hddf : ContDiff ℝ ∞ (deriv (deriv (f : ℝ → ℝ))) :=
    (contDiff_infty_iff_deriv.mp hdf).2
  obtain ⟨C₁, hC₁⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous hdf.continuous
  obtain ⟨C₂, hC₂⟩ :=
    f.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hddf.continuous
  refine ⟨f, max 1 (max C₁ C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hf, ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨f.nonneg, f.le_one⟩
  · intro u hu
    apply f.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hu
  · intro u hu
    apply f.zero_of_le_dist
    simpa only [Real.dist_eq, sub_zero] using hu
  · intro u
    constructor
    · calc
        |deriv (f : ℝ → ℝ) u| ≤ C₁ := by
          simpa only [Real.norm_eq_abs] using hC₁ u
        _ ≤ max 1 (max C₁ C₂) :=
          (le_max_left C₁ C₂).trans (le_max_right 1 (max C₁ C₂))
    · calc
        |deriv (deriv (f : ℝ → ℝ)) u| ≤ C₂ := by
          simpa only [Real.norm_eq_abs] using hC₂ u
        _ ≤ max 1 (max C₁ C₂) :=
          (le_max_right C₁ C₂).trans (le_max_right 1 (max C₁ C₂))

/-- The same fixed template gives the source cutoff at every physical scale.
The equalities expose both chain-rule factors before the uniform estimates. -/
theorem actual_profile_scaled_cutoff_exists :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 < C ∧
      ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ p : Parameters,
        let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
        ContDiff ℝ ∞ χ ∧
        (∀ x : ℝ,
          deriv χ x = deriv φ ((x + s p) / Real.sqrt p.delta) / Real.sqrt p.delta ∧
          deriv (deriv χ) x =
            deriv (deriv φ) ((x + s p) / Real.sqrt p.delta) / p.delta) ∧
        (∀ x : ℝ, |deriv χ x| ≤ C / Real.sqrt p.delta ∧
          |deriv (deriv χ) x| ≤ C / p.delta) := by
  obtain ⟨φ, C, hC, hφ, hφrange, hφone, hφzero, hφbound⟩ :=
    actual_profile_fixed_cutoff_exists
  refine ⟨φ, C, hC, hφ, hφrange, hφone, hφzero, hφbound, ?_⟩
  intro p
  let r : ℝ := Real.sqrt p.delta
  let a : ℝ → ℝ := fun x => (x + s p) / r
  let χ : ℝ → ℝ := fun x => φ (a x)
  change ContDiff ℝ ∞ χ ∧ _
  have hr : 0 < r := Real.sqrt_pos.mpr p.delta_pos
  have hrmul : r * r = p.delta := by
    simpa only [pow_two] using Real.sq_sqrt p.delta_pos.le
  have ha (x : ℝ) : HasDerivAt a (1 / r) x :=
    ((hasDerivAt_id x).add_const (s p)).div_const r
  have hdφ : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp hφ).1
  have hdφ' : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).1
  have hfirst (x : ℝ) : deriv χ x = deriv φ (a x) / r := by
    simpa only [Function.comp_def, mul_one_div] using
      ((hdφ (a x)).hasDerivAt.comp x (ha x)).deriv
  have hfirst_fun : deriv χ = fun x => deriv φ (a x) / r := funext hfirst
  have hsecond (x : ℝ) : deriv (deriv χ) x = deriv (deriv φ) (a x) / p.delta := by
    rw [hfirst_fun]
    simpa only [Function.comp_def, mul_one_div, div_div, hrmul] using
      (((hdφ' (a x)).hasDerivAt.comp x (ha x)).div_const r).deriv
  refine ⟨hφ.comp ((contDiff_id.add contDiff_const).div_const r),
    fun x => ⟨hfirst x, hsecond x⟩, ?_⟩
  intro x
  constructor
  · rw [hfirst x, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hφbound (a x)).1 hr.le
  · rw [hsecond x, abs_div, abs_of_pos p.delta_pos]
    exact div_le_div_of_nonneg_right (hφbound (a x)).2 p.delta_pos.le

/-- Exact first and second derivatives of the actual entropy saddle profile. -/
theorem actual_saddle_profile_derivatives
    (p : Parameters) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let n : ℝ := p.N
    let β : ℝ := beta p
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential β
    let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope β
    let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - β
    let E : ℝ → ℝ := fun y => Real.exp (n * FP y)
    let gS : ℝ → ℝ := fun y => Real.cosh (β * y) * E y
    HasDerivAt gS
      ((β * Real.sinh (β * x) + n * Real.cosh (β * x) * T x) * E x) x ∧
    HasDerivAt (deriv gS)
      ((β ^ 2 * Real.cosh (β * x) +
        2 * β * n * Real.sinh (β * x) * T x +
        n * Real.cosh (β * x) * Q x +
        n ^ 2 * Real.cosh (β * x) * (T x) ^ 2) * E x) x := by
  dsimp only
  let n : ℝ := p.N
  let β : ℝ := beta p
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential β
  let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope β
  let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - β
  let E : ℝ → ℝ := fun y => Real.exp (n * FP y)
  let gS : ℝ → ℝ := fun y => Real.cosh (β * y) * E y
  let D : ℝ → ℝ := fun y =>
    β * Real.sinh (β * y) + (n * Real.cosh (β * y)) * T y
  change HasDerivAt gS (D x * E x) x ∧
    HasDerivAt (deriv gS)
      ((β ^ 2 * Real.cosh (β * x) +
        2 * β * n * Real.sinh (β * x) * T x +
        n * Real.cosh (β * x) * Q x +
        n ^ 2 * Real.cosh (β * x) * (T x) ^ 2) * E x) x
  have hlinear (y : ℝ) :
      HasDerivAt (fun z : ℝ => β * z) β y := by
    convert (hasDerivAt_id y).const_mul β using 1 <;> simp only [id_eq, mul_one]
  have hT (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt T (Q y) y := by
    convert (CurieWeiss.hasDerivAt_artanh_exact y hy).sub
      ((hasDerivAt_id y).const_mul β) using 1
    · rfl
    · simp only [Q, mul_one]
  have hE (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt E (E y * (n * T y)) y :=
    ((CurieWeiss.hasDerivAt_entropyPotential β y hy).const_mul n).exp
  have hfirst (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt gS (D y * E y) y := by
    convert ((hlinear y).cosh).mul (hE y hy) using 1 <;>
      dsimp only [gS, D] <;> ring
  have hD := (((hlinear x).sinh).const_mul β).add
    ((((hlinear x).cosh).const_mul n).mul (hT x hx))
  have hsecond :
      HasDerivAt (fun y => D y * E y)
        ((β ^ 2 * Real.cosh (β * x) +
          2 * β * n * Real.sinh (β * x) * T x +
          n * Real.cosh (β * x) * Q x +
          n ^ 2 * Real.cosh (β * x) * (T x) ^ 2) * E x) x := by
    convert hD.mul (hE x hx) using 1 <;>
      simp only [Pi.add_apply, Pi.mul_apply] <;> ring
  refine ⟨hfirst x hx, hsecond.congr_of_eventuallyEq ?_⟩
  -- The derivative formula is local to the analytic interval, not global.
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (hfirst y hy).deriv

/-- The actual saddle profile is C² and its actual second derivative is
integrable on every source saddle interval. No derivative estimates are assumed. -/
theorem actual_saddle_profile_regularity
    (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) :
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let gS : ℝ → ℝ := fun x =>
      Real.cosh (beta p * x) * Real.exp ((p.N : ℝ) * FP x)
    ContDiffOn ℝ 2 gS (Icc (position p i.val) 0) ∧
      IntervalIntegrable (fun x : ℝ => |deriv (deriv gS) x|)
        volume (position p i.val) 0 := by
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let gS : ℝ → ℝ := fun x =>
    Real.cosh (beta p * x) * Real.exp ((p.N : ℝ) * FP x)
  change ContDiffOn ℝ 2 gS (Icc (position p i.val) 0) ∧ _
  have hwindow : Icc (position p i.val) 0 ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    have hi := (initial_position_sqrt_bounds p hK i).1
    have hyabs : |y| ≤ 2 * Real.sqrt p.delta := by
      apply abs_le.mpr
      exact ⟨(abs_le.mp hi).1.trans hy.1,
        hy.2.trans (by positivity)⟩
    exact (centered_thermodynamicSlope_derivative_bounds p y hyabs).1
  have hsmooth : ContDiffOn ℝ 2 gS (Ioo (-1 : ℝ) 1) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hp : 1 + x ≠ 0 := ne_of_gt (by linarith only [hx.1])
    have hm : 1 - x ≠ 0 := ne_of_gt (by linarith only [hx.2])
    have hplus : ContDiffAt ℝ 2 (fun y : ℝ => 1 + y) x :=
      contDiffAt_const.add contDiffAt_id
    have hminus : ContDiffAt ℝ 2 (fun y : ℝ => 1 - y) x :=
      contDiffAt_const.sub contDiffAt_id
    have hF : ContDiffAt ℝ 2 FP x := by
      change ContDiffAt ℝ 2
        (fun y : ℝ =>
          ((1 + y) * Real.log (1 + y) +
            (1 - y) * Real.log (1 - y)) / 2 - beta p * y ^ 2 / 2) x
      exact (((hplus.mul (hplus.log hp)).add
        (hminus.mul (hminus.log hm))).div_const 2).sub
          ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 2)
    exact ((contDiffAt_const.mul contDiffAt_id).cosh).mul
      (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hF))
  have hderiv : ContDiffOn ℝ 1 (deriv gS) (Ioo (-1 : ℝ) 1) :=
    hsmooth.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hcontinuous : ContinuousOn (fun x : ℝ => |deriv (deriv gS) x|)
      (Icc (position p i.val) 0) :=
    (hderiv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).abs.mono hwindow
  exact ⟨hsmooth.mono hwindow,
    ContinuousOn.intervalIntegrable_of_Icc (initial_position_neg p i hK).le hcontinuous⟩

/-- The actual saddle profile has the source's uniform second-derivative L¹ cost.
All constants are chosen before the model parameters and nearest initial state. -/
theorem actual_saddle_profile_L1 :
    ∃ (C K0 : ℝ), 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let gS : ℝ → ℝ := fun x =>
          Real.cosh (beta p * x) * Real.exp ((p.N : ℝ) * FP x)
        ContDiffOn ℝ 2 gS (Icc (position p i.val) 0) ∧
        IntervalIntegrable (fun x : ℝ => |deriv (deriv gS) x|)
          volume (position p i.val) 0 ∧
        (∫ x in position p i.val..0, |deriv (deriv gS) x|) ≤ C / w p := by
  obtain ⟨c, hc, Cp, hCp, Kp, hKp, hphase⟩ := uniform_phase_localization
  obtain ⟨M, hM, hmoment⟩ := gaussian_moments_upto_four c hc
  let H : ℝ := Real.cosh (101 / 100 : ℝ)
  let B : ℝ := 36 * H * Cp
  have hH : 0 < H := Real.cosh_pos _
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨2 * B * M, max 1 Kp, by positivity, le_max_left _ _, ?_⟩
  intro p i hp
  have hK : 1 ≤ K p := (le_max_left 1 Kp).trans hp
  have hpPhase : Kp ≤ K p := (le_max_right 1 Kp).trans hp
  let n : ℝ := p.N
  let β : ℝ := beta p
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential β
  let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope β
  let Q : ℝ → ℝ := fun x => 1 / (1 - x ^ 2) - β
  let E : ℝ → ℝ := fun x => Real.exp (n * FP x)
  let gS : ℝ → ℝ := fun x => Real.cosh (β * x) * E x
  let d : ℝ := n * p.delta
  let G : ℝ → ℝ := fun x => Real.exp (-c * x ^ 2 / w p ^ 2)
  let P : ℝ → ℝ := fun x => |x| ^ 2 * G x
  let J : ℝ → ℝ := fun x => B * d * (G x + d * P x)
  change ContDiffOn ℝ 2 gS (Icc (position p i.val) 0) ∧
    IntervalIntegrable (fun x : ℝ => |deriv (deriv gS) x|)
      volume (position p i.val) 0 ∧
    (∫ x in position p i.val..0, |deriv (deriv gS) x|) ≤ (2 * B * M) / w p
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast p.N_pos
  have hd : 0 < d := mul_pos hn p.delta_pos
  have hδ1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hδsq : p.delta ^ 2 ≤ p.delta := by
    nlinarith only [p.delta_pos, hδ1]
  have hd1 : 1 ≤ d := hK.trans (mul_le_mul_of_nonneg_left hδsq hn.le)
  have hw : 0 < w p := w_pos p
  have hw2 : w p ^ 2 = 1 / d := by
    dsimp only [w, d, n]
    rw [one_div_pow, Real.sq_sqrt (mul_pos hn p.delta_pos).le]
  have hdinv : d = 1 / w p ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hw.ne')).2
    rw [hw2]
    field_simp [hd.ne']
  have hβ : 0 < β := by dsimp only [β, beta]; linarith only [p.delta_pos]
  have hβ2 : β ≤ 2 := by dsimp only [β, beta]; linarith only [p.delta_le]
  have hβ101 : β ≤ 101 / 100 := by
    dsimp only [β, beta]; linarith only [p.delta_le]
  obtain ⟨hreg, hint⟩ := actual_saddle_profile_regularity p i hK
  refine ⟨hreg, hint, ?_⟩
  have hpoint (x : ℝ) (hx : x ∈ Icc (position p i.val) 0) :
      |deriv (deriv gS) x| ≤ J x := by
    have hi := (initial_position_sqrt_bounds p hK i).1
    have hxsmall : |x| ≤ 2 * Real.sqrt p.delta :=
      abs_le.mpr ⟨(abs_le.mp hi).1.trans hx.1, hx.2.trans (by positivity)⟩
    obtain ⟨hxopen, hQ⟩ := centered_thermodynamicSlope_derivative_bounds p x hxsmall
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hxopen.1.le, hxopen.2.le⟩
    have hz := centered_thermodynamicSlope_zero p 0 (Or.inr rfl)
    have hT : |T x| ≤ 6 * p.delta * |x| := by
      have ht := centered_thermodynamicSlope_lipschitz p 0 x
        (by simp only [abs_zero]; positivity) hxsmall
      simpa only [T, β, beta, hz, sub_zero] using ht
    have hu : |β * x| ≤ 101 / 100 := by
      rw [abs_mul, abs_of_pos hβ]
      exact (mul_le_of_le_one_right hβ.le hx1).trans hβ101
    have hA : Real.cosh (β * x) ≤ H :=
      Real.cosh_le_cosh.mpr (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 101 / 100)] using hu)
    have hSinh : |Real.sinh (β * x)| ≤ Real.cosh (β * x) := by
      have hs := Real.cosh_sq (β * x)
      have ha := abs_nonneg (Real.sinh (β * x))
      have hp := Real.cosh_pos (β * x)
      have he := sq_abs (Real.sinh (β * x))
      nlinarith only [hs, ha, hp, he]
    have hS : |Real.sinh (β * x)| ≤ H := hSinh.trans hA
    have hβsq : β ^ 2 ≤ 4 := by nlinarith only [hβ2, hβ]
    have h1 : |β ^ 2 * Real.cosh (β * x)| ≤ 4 * H := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul hβsq hA (Real.cosh_pos _).le (by norm_num)
    have h2 : |2 * β * n * Real.sinh (β * x) * T x| ≤
        24 * H * d * |x| := by
      calc
        _ = (2 * β * n) * (|Real.sinh (β * x)| * |T x|) := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hβ, abs_of_pos hn]
          ring
        _ ≤ (4 * n) * (H * (6 * p.delta * |x|)) := by
          apply mul_le_mul
          · have hm := mul_le_mul_of_nonneg_right hβ2 hn.le
            nlinarith only [hm]
          · exact mul_le_mul hS hT (abs_nonneg _) hH.le
          · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
          · positivity
        _ = _ := by dsimp only [d]; ring
    have h3 : |n * Real.cosh (β * x) * Q x| ≤ 6 * H * d := by
      calc
        _ = (n * Real.cosh (β * x)) * |Q x| := by
          rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_pos (Real.cosh_pos _)]
        _ ≤ (n * H) * (6 * p.delta) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA hn.le) hQ
            (abs_nonneg _) (mul_nonneg hn.le hH.le)
        _ = _ := by dsimp only [d]; ring
    have h4 : |n ^ 2 * Real.cosh (β * x) * (T x) ^ 2| ≤
        36 * H * d ^ 2 * x ^ 2 := by
      calc
        _ = (n ^ 2 * Real.cosh (β * x)) * |T x| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg n),
            abs_of_pos (Real.cosh_pos _), abs_pow]
        _ ≤ (n ^ 2 * H) * (6 * p.delta * |x|) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (sq_nonneg n))
            (pow_le_pow_left₀ (abs_nonneg _) hT 2)
            (sq_nonneg _) (mul_nonneg (sq_nonneg n) hH.le)
        _ = _ := by dsimp only [d]; rw [mul_pow, mul_pow, sq_abs]; ring
    have hsum :
        |β ^ 2 * Real.cosh (β * x) +
          2 * β * n * Real.sinh (β * x) * T x +
          n * Real.cosh (β * x) * Q x +
          n ^ 2 * Real.cosh (β * x) * (T x) ^ 2| ≤
          4 * H + 24 * H * d * |x| + 6 * H * d +
            36 * H * d ^ 2 * x ^ 2 := by
      have habcd (a b c d : ℝ) :
          |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
        linarith only [abs_add_le (a + b + c) d,
          abs_add_le (a + b) c, abs_add_le a b]
      exact (habcd _ _ _ _).trans
        (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
    have hcoef :
        |β ^ 2 * Real.cosh (β * x) +
          2 * β * n * Real.sinh (β * x) * T x +
          n * Real.cosh (β * x) * Q x +
          n ^ 2 * Real.cosh (β * x) * (T x) ^ 2| ≤
          36 * H * d * (1 + d * x ^ 2) := by
      have hlin := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 24 * H * d)
      have hconstant := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 4 * H)
      nlinarith only [hsum, hlin, hconstant, mul_nonneg hH.le hd.le]
    have hEbound : E x ≤ Cp * G x := by
      have he := (hphase p hpPhase).2 i x hx.1 hx.2
      exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans he
    have heq := (actual_saddle_profile_derivatives p x hxopen).2.deriv
    calc
      _ = |β ^ 2 * Real.cosh (β * x) +
          2 * β * n * Real.sinh (β * x) * T x +
          n * Real.cosh (β * x) * Q x +
          n ^ 2 * Real.cosh (β * x) * (T x) ^ 2| * E x := by
        rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (36 * H * d * (1 + d * x ^ 2)) * (Cp * G x) :=
        mul_le_mul hcoef hEbound (Real.exp_pos _).le (by positivity)
      _ = J x := by dsimp only [J, P, B]; rw [sq_abs]; ring
  have h0 : Integrable G ∧ (∫ x : ℝ, G x) ≤ M * w p := by
    simpa only [sub_zero, pow_zero, one_mul, zero_add, pow_one] using
      hmoment 0 (w p) hw 0 (by norm_num)
  have h2 : Integrable P ∧ (∫ x : ℝ, P x) ≤ M * w p ^ 3 := by
    simpa only [sub_zero] using hmoment 0 (w p) hw 2 (by norm_num)
  have hJ : Integrable J := (h0.1.add (h2.1.const_mul d)).const_mul (B * d)
  have hJnonneg (x : ℝ) : 0 ≤ J x := by
    dsimp only [J, P, G]
    positivity
  have hxi : position p i.val ≤ 0 := (initial_position_neg p i hK).le
  calc
    _ ≤ ∫ x in position p i.val..0, J x :=
      intervalIntegral.integral_mono_on hxi hint hJ.intervalIntegrable hpoint
    _ = ∫ x in Ioc (position p i.val) 0, J x :=
      intervalIntegral.integral_of_le hxi
    _ ≤ ∫ x : ℝ, J x :=
      setIntegral_le_integral hJ (Filter.Eventually.of_forall hJnonneg)
    _ = B * d * ((∫ x : ℝ, G x) + d * (∫ x : ℝ, P x)) := by
      dsimp only [J]
      rw [integral_const_mul, integral_add h0.1 (h2.1.const_mul d), integral_const_mul]
    _ ≤ B * d * (M * w p + d * (M * w p ^ 3)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add h0.2 (mul_le_mul_of_nonneg_left h2.2 hd.le))
        (mul_nonneg hB.le hd.le)
    _ = (2 * B * M) / w p := by
      rw [hdinv]
      field_simp [hw.ne']
      <;> ring

/-- The literal well product is globally smooth after localization, including
at the two singular coordinates of its uncut amplitude. -/
private theorem actual_well_profile_regular_of_cutoff
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : ∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0)
    (p : Parameters) (hK : 1 ≤ K p) :
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
    let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
      Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
    ContDiff ℝ 2 gW ∧ HasCompactSupport gW ∧
      Function.support gW ⊆ Ioo (-1 : ℝ) 0 ∧
      Integrable (fun x : ℝ => |deriv (deriv gW) x|) := by
  let r : ℝ := Real.sqrt p.delta
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let χ : ℝ → ℝ := fun x => φ ((x + s p) / r)
  let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
    Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
  let S : Set ℝ := Icc (-s p - r / 4) (-s p + r / 4)
  change ContDiff ℝ 2 gW ∧ HasCompactSupport gW ∧
    Function.support gW ⊆ Ioo (-1 : ℝ) 0 ∧
    Integrable (fun x : ℝ => |deriv (deriv gW) x|)
  have hr : 0 < r := Real.sqrt_pos.mpr p.delta_pos
  have hr2 : r ^ 2 = p.delta := Real.sq_sqrt p.delta_pos.le
  have hrsmall : r ≤ 1 / 10 := by
    nlinarith only [hr2, hr, p.delta_le]
  have hs := localization_root_rounding_bounds p hK
  have hχ : ContDiff ℝ 2 χ :=
    (hφ.of_le (by simp)).comp ((contDiff_id.add contDiff_const).div_const r)
  have hχzero (x : ℝ) (hx : r / 4 ≤ |x + s p|) : χ x = 0 := by
    apply hzero
    rw [abs_div, abs_of_pos hr]
    apply (le_div_iff₀ hr).2
    linarith only [hx]
  have hsupport : Function.support gW ⊆ S := by
    intro x hx
    change gW x ≠ 0 at hx
    have hdist : |x + s p| ≤ r / 4 := by
      by_contra hnot
      have hz := hχzero x (le_of_lt (lt_of_not_ge hnot))
      apply hx
      dsimp only [gW]
      rw [hz, mul_zero]
    exact ⟨by linarith only [(abs_le.mp hdist).1],
      by linarith only [(abs_le.mp hdist).2]⟩
  have hSphysical : S ⊆ Ioo (-1 : ℝ) 0 := by
    intro x hx
    constructor <;> nlinarith only [hx.1, hx.2, hs.1, hs.2.1, hrsmall, hr]
  have hcompact : HasCompactSupport gW :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport
  have hsmooth : ContDiff ℝ 2 gW := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |x + s p| < r / 2
    · have hxphysical : x ∈ Ioo (-1 : ℝ) 1 := by
        have hxa := abs_lt.mp hx
        constructor <;> nlinarith only [hxa.1, hxa.2, hs.1, hs.2.1, hrsmall, hr]
      have hden : 0 < 1 - x ^ 2 := by
        have hp : 0 < 1 + x := by linarith only [hxphysical.1]
        have hm : 0 < 1 - x := by linarith only [hxphysical.2]
        nlinarith only [mul_pos hp hm]
      have hroot : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hden
      have hA : ContDiffAt ℝ 2 (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹) x :=
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hden.ne').inv hroot.ne'
      have hp : 1 + x ≠ 0 := ne_of_gt (by linarith only [hxphysical.1])
      have hm : 1 - x ≠ 0 := ne_of_gt (by linarith only [hxphysical.2])
      have hplus : ContDiffAt ℝ 2 (fun y : ℝ => 1 + y) x :=
        contDiffAt_const.add contDiffAt_id
      have hminus : ContDiffAt ℝ 2 (fun y : ℝ => 1 - y) x :=
        contDiffAt_const.sub contDiffAt_id
      have hF : ContDiffAt ℝ 2 FP x := by
        change ContDiffAt ℝ 2
          (fun y : ℝ => ((1 + y) * Real.log (1 + y) +
            (1 - y) * Real.log (1 - y)) / 2 - beta p * y ^ 2 / 2) x
        exact (((hplus.mul (hplus.log hp)).add
          (hminus.mul (hminus.log hm))).div_const 2).sub
            ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 2)
      exact (hA.mul (Real.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (hF.sub contDiffAt_const)).neg)).mul hχ.contDiffAt
    · have hstrict : r / 4 < |x + s p| := by
        have hle := le_of_not_gt hx
        linarith only [hle, hr]
      have hcont : Continuous (fun y : ℝ => |y + s p|) :=
        (continuous_id.add continuous_const).abs
      have hnear : ∀ᶠ y in 𝓝 x, r / 4 < |y + s p| :=
        hcont.continuousAt.eventually (Ioi_mem_nhds hstrict)
      have hlocal : gW =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
        filter_upwards [hnear] with y hy
        have hz := hχzero y hy.le
        dsimp only [gW]
        rw [hz, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hlocal
  have hderiv : ContDiff ℝ 1 (deriv gW) := hsmooth.deriv'
  have hcontinuous : Continuous (deriv (deriv gW)) := hderiv.continuous_deriv_one
  have hint : Integrable (deriv (deriv gW)) :=
    hcontinuous.integrable_of_hasCompactSupport hcompact.deriv.deriv
  refine ⟨hsmooth, hcompact, hsupport.trans hSphysical, ?_⟩
  simpa only [Real.norm_eq_abs] using hint.norm

/-- One fixed source cutoff produces the actual globally C² compactly supported
well profile for every parameter set in the barrier regime. -/
theorem actual_well_profile_regularity_exists :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 < C ∧
      ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ p : Parameters, 1 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
        let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
          Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
        (∀ x : ℝ, |deriv χ x| ≤ C / Real.sqrt p.delta ∧
          |deriv (deriv χ) x| ≤ C / p.delta) ∧
        ContDiff ℝ 2 gW ∧ HasCompactSupport gW ∧
        Function.support gW ⊆ Ioo (-1 : ℝ) 0 ∧
        Integrable (fun x : ℝ => |deriv (deriv gW) x|) := by
  obtain ⟨φ, C, hC, hφ, hrange, hone, hzero, hbound, hscale⟩ :=
    actual_profile_scaled_cutoff_exists
  refine ⟨φ, C, hC, hφ, hrange, hone, hzero, hbound, ?_⟩
  intro p hK
  exact ⟨(hscale p).2.2, actual_well_profile_regular_of_cutoff φ hφ hzero p hK⟩

theorem actual_well_amplitude_derivatives
    (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let A : ℝ → ℝ := fun y => (Real.sqrt (1 - y ^ 2))⁻¹
    HasDerivAt A (x / (Real.sqrt (1 - x ^ 2)) ^ 3) x ∧
    HasDerivAt (deriv A)
      ((1 + 2 * x ^ 2) / (Real.sqrt (1 - x ^ 2)) ^ 5) x := by
  let R : ℝ → ℝ := fun y => Real.sqrt (1 - y ^ 2)
  let A : ℝ → ℝ := fun y => (R y)⁻¹
  let D : ℝ → ℝ := fun y => y / (R y) ^ 3
  change HasDerivAt A (D x) x ∧
    HasDerivAt (deriv A) ((1 + 2 * x ^ 2) / (R x) ^ 5) x
  have hden (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      0 < 1 - y ^ 2 := by
    nlinarith only [mul_pos (show 0 < 1 + y by linarith only [hy.1])
      (show 0 < 1 - y by linarith only [hy.2])]
  have hpos (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      0 < R y := Real.sqrt_pos.mpr (hden y hy)
  have hpoly (y : ℝ) :
      HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    apply (((hasDerivAt_id y).pow 2).const_sub 1).congr_deriv
    change -(2 * y ^ 1 * 1) = -2 * y
    ring
  have hR (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt R (-y / R y) y := by
    apply ((hpoly y).sqrt (hden y hy).ne').congr_deriv
    change (-2 * y) / (2 * R y) = -y / R y
    field_simp [(hpos y hy).ne'] <;> ring
  have hfirst (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt A (D y) y := by
    apply ((hR y hy).inv (hpos y hy).ne').congr_deriv
    change -(-y / R y) / (R y) ^ 2 = y / (R y) ^ 3
    field_simp [(hpos y hy).ne'] <;> ring
  have hD :
      HasDerivAt D
        (((R x) ^ 2 + 3 * x ^ 2) / (R x) ^ 5) x := by
    apply ((hasDerivAt_id x).div ((hR x hx).pow 3)
      (pow_ne_zero 3 (hpos x hx).ne')).congr_deriv
    change (1 * (R x) ^ 3 - x * (3 * (R x) ^ 2 * (-x / R x))) /
      ((R x) ^ 3) ^ 2 = ((R x) ^ 2 + 3 * x ^ 2) / (R x) ^ 5
    field_simp [(hpos x hx).ne'] <;> ring
  have hsq : (R x) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (hden x hx).le
  have hD' :
      HasDerivAt D ((1 + 2 * x ^ 2) / (R x) ^ 5) x := by
    apply hD.congr_deriv
    rw [hsq]
    ring
  refine ⟨hfirst x hx, hD'.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (hfirst y hy).deriv

private theorem actual_well_exp_derivatives
    (p : Parameters) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let n : ℝ := p.N
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope (beta p)
    let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - beta p
    let E : ℝ → ℝ := fun y => Real.exp (-(n * (FP y - FP (s p))))
    HasDerivAt E (-n * T x * E x) x ∧
    HasDerivAt (deriv E) ((n ^ 2 * (T x) ^ 2 - n * Q x) * E x) x := by
  let n : ℝ := p.N
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope (beta p)
  let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - beta p
  let E : ℝ → ℝ := fun y => Real.exp (-(n * (FP y - FP (s p))))
  change HasDerivAt E (-n * T x * E x) x ∧
    HasDerivAt (deriv E) ((n ^ 2 * (T x) ^ 2 - n * Q x) * E x) x
  have hE (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt E (-n * T y * E y) y := by
    have h := ((((CurieWeiss.hasDerivAt_entropyPotential (beta p) y hy).sub_const
      (FP (s p))).const_mul n).neg).exp
    apply h.congr_deriv
    change E y * -(n * T y) = -n * T y * E y
    ring
  have hT : HasDerivAt T (Q x) x := by
    convert (CurieWeiss.hasDerivAt_artanh_exact x hx).sub
      ((hasDerivAt_id x).const_mul (beta p)) using 1
    · rfl
    · simp only [Q, mul_one]
  have hlocal : deriv E =ᶠ[𝓝 x] (fun y => -n * T y * E y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hE y hy).deriv
  have hraw := ((hT.const_mul (-n)).mul (hE x hx)).congr_of_eventuallyEq hlocal
  refine ⟨hE x hx, ?_⟩
  convert hraw using 1 <;> ring

/-- Local product differentiation, used only with the actual amplitude,
centered entropy exponential and constructed cutoff below. -/
private theorem second_deriv_three_local
    (A E χ : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (x : ℝ) (hx : x ∈ U)
    (hA : ∀ y ∈ U, DifferentiableAt ℝ A y)
    (hE : ∀ y ∈ U, DifferentiableAt ℝ E y)
    (hχ : ∀ y ∈ U, DifferentiableAt ℝ χ y)
    (a2 e2 c2 : ℝ)
    (hAA : HasDerivAt (deriv A) a2 x)
    (hEE : HasDerivAt (deriv E) e2 x)
    (hCC : HasDerivAt (deriv χ) c2 x) :
    deriv (deriv (fun y => A y * E y * χ y)) x =
      a2 * E x * χ x + 2 * deriv A x * deriv E x * χ x +
      2 * deriv A x * E x * deriv χ x + A x * e2 * χ x +
      2 * A x * deriv E x * deriv χ x + A x * E x * c2 := by
  have ha := (hA x hx).hasDerivAt
  have he := (hE x hx).hasDerivAt
  have hc := (hχ x hx).hasDerivAt
  have hlocal : deriv (fun y => A y * E y * χ y) =ᶠ[𝓝 x]
      (fun y => (deriv A y * E y + A y * deriv E y) * χ y +
        A y * E y * deriv χ y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (((hA y hy).hasDerivAt.mul (hE y hy).hasDerivAt).mul
      (hχ y hy).hasDerivAt).deriv
  have hraw := ((((hAA.mul he).add (ha.mul hEE)).mul hc).add
    ((ha.mul he).mul hCC)).congr_of_eventuallyEq hlocal
  convert hraw.deriv using 1 <;> simp only [Pi.add_apply, Pi.mul_apply] <;> ring

private theorem abs_mul_three_bound
    (a b c A B C : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg b)
    ((abs_nonneg a).trans ha)) hc (abs_nonneg c)
      (mul_nonneg ((abs_nonneg a).trans ha) ((abs_nonneg b).trans hb))

private theorem abs_six_bound (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith only [abs_add_le (a + b + c + d + e) f,
    abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
    abs_add_le (a + b) c, abs_add_le a b]

private theorem actual_well_L1_of_cutoff
    (φ : ℝ → ℝ) (Cφ : ℝ) (hCφ : 0 < Cφ) (hφ : ContDiff ℝ ∞ φ)
    (hrange : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1)
    (hzero : ∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0)
    (hscaled : ∀ p : Parameters,
      let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
      ∀ x : ℝ, |deriv χ x| ≤ Cφ / Real.sqrt p.delta ∧
        |deriv (deriv χ) x| ≤ Cφ / p.delta) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ p : Parameters, 1 ≤ K p →
      let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
      let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
      let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
        Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
      (∫ x : ℝ, |deriv (deriv gW) x|) ≤ Cw / w p := by
  obtain ⟨M, hM, hmoment⟩ := gaussian_moments_upto_four (1 / 6) (by norm_num)
  refine ⟨300 * (1 + Cφ) * M, by positivity, ?_⟩
  intro p hK
  have hδ := p.delta_pos
  let n : ℝ := p.N
  let r : ℝ := Real.sqrt p.delta
  let d : ℝ := n * p.delta
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope (beta p)
  let Q : ℝ → ℝ := fun x => 1 / (1 - x ^ 2) - beta p
  let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
  let E : ℝ → ℝ := fun x => Real.exp (-(n * (FP x - FP (s p))))
  let χ : ℝ → ℝ := fun x => φ ((x + s p) / r)
  let gW : ℝ → ℝ := fun x => A x * E x * χ x
  let G : ℝ → ℝ := fun x => Real.exp (-(1 / 6 : ℝ) * (x + s p) ^ 2 / w p ^ 2)
  let P1 : ℝ → ℝ := fun x => |x + s p| * G x
  let P2 : ℝ → ℝ := fun x => |x + s p| ^ 2 * G x
  let a0 : ℝ := 96 + 12 * d + 16 * Cφ / r + 2 * Cφ / p.delta
  let a1 : ℝ := 96 * d + 24 * Cφ * d / r
  let a2 : ℝ := 72 * d ^ 2
  let J : ℝ → ℝ := fun x => a0 * G x + a1 * P1 x + a2 * P2 x
  change (∫ x : ℝ, |deriv (deriv gW) x|) ≤ (300 * (1 + Cφ) * M) / w p
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast p.N_pos
  have hr : 0 < r := Real.sqrt_pos.mpr p.delta_pos
  have hr2 : r ^ 2 = p.delta := Real.sq_sqrt p.delta_pos.le
  have hrsmall : r ≤ 1 / 10 := by nlinarith only [hr2, hr, p.delta_le]
  have hd : 0 < d := mul_pos hn p.delta_pos
  have hw : 0 < w p := w_pos p
  have hw2 : w p ^ 2 = 1 / d := by
    dsimp only [w, d, n]
    rw [one_div_pow, Real.sq_sqrt (mul_pos hn p.delta_pos).le]
  have hdinv : d = 1 / w p ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hw.ne')).2
    rw [hw2]
    field_simp [hd.ne']
  have hwr : w p ≤ r := by
    rw [w_eq_sqrt_delta_div_sqrt_K]
    apply div_le_self hr.le
    exact (Real.le_sqrt' (by norm_num)).2 (by simpa only [one_pow] using hK)
  have hwδ : w p ^ 2 ≤ p.delta := by
    have hh := pow_le_pow_left₀ hw.le hwr 2
    simpa only [hr2] using hh
  have hw1 : w p ≤ 1 := hwr.trans (hrsmall.trans (by norm_num))
  have hw21 : w p ^ 2 ≤ 1 := by nlinarith only [hw1, hw]
  have hw2r : w p ^ 2 ≤ r := hwδ.trans (by nlinarith only [hr2, hrsmall, hr])
  have hχsmooth : ContDiff ℝ ∞ χ :=
    hφ.comp ((contDiff_id.add contDiff_const).div_const r)
  have hχdiff := (contDiff_infty_iff_deriv.mp hχsmooth).1
  have hχdiff' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hχsmooth).2).1
  have hJnonneg (x : ℝ) : 0 ≤ J x := by dsimp only [J, a0, a1, a2, P1, P2, G]; positivity
  have hpoint (x : ℝ) : |deriv (deriv gW) x| ≤ J x := by
    by_cases hxs : |x + s p| ≤ r / 4
    · have hs := localization_root_rounding_bounds p hK
      have hxsmall : |x| ≤ 2 * Real.sqrt p.delta := by
        apply abs_le.mpr
        constructor <;> nlinarith only [(abs_le.mp hxs).1, (abs_le.mp hxs).2, hs.1, hs.2.1]
      obtain ⟨hxopen, hQ⟩ := centered_thermodynamicSlope_derivative_bounds p x hxsmall
      have hx0 : x ≤ 0 := by nlinarith only [(abs_le.mp hxs).2, hs.1, hr]
      have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hxopen.1.le, hxopen.2.le⟩
      have hx2 : x ^ 2 ≤ 4 * p.delta := by
        have hh := pow_le_pow_left₀ (abs_nonneg x) hxsmall 2
        rw [sq_abs, mul_pow, Real.sq_sqrt p.delta_pos.le] at hh
        norm_num at hh
        exact hh
      have hden : 0 < 1 - x ^ 2 := by nlinarith only [hx2, p.delta_le]
      let R : ℝ := Real.sqrt (1 - x ^ 2)
      have hR : 0 < R := Real.sqrt_pos.mpr hden
      have hRsq : R ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hden.le
      have hRhalf : 1 / 2 ≤ R := by nlinarith only [hRsq, hR, hx2, p.delta_le]
      have hR3 : (1 / 8 : ℝ) ≤ R ^ 3 := by
        simpa only [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num] using
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hRhalf 3
      have hR5 : (1 / 32 : ℝ) ≤ R ^ 5 := by
        simpa only [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num] using
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hRhalf 5
      have hamp := actual_well_amplitude_derivatives x hxopen
      have hA : |A x| ≤ 2 := by
        rw [abs_of_pos (inv_pos.mpr hR)]
        rw [← one_div R]
        exact (div_le_iff₀ hR).2 (by nlinarith only [hRhalf])
      have hA1 : |deriv A x| ≤ 8 := by
        rw [hamp.1.deriv, abs_div, abs_of_pos (pow_pos hR 3)]
        exact (div_le_iff₀ (pow_pos hR 3)).2 (by nlinarith only [hx1, hR3])
      have hA2 : |deriv (deriv A) x| ≤ 96 := by
        rw [hamp.2.deriv, abs_div, abs_of_pos (pow_pos hR 5),
          abs_of_pos (by positivity : 0 < 1 + 2 * x ^ 2)]
        exact (div_le_iff₀ (pow_pos hR 5)).2 (by nlinarith only [hx2, p.delta_le, hR5])
      have hz := centered_thermodynamicSlope_zero p (-s p) (Or.inl rfl)
      have hcenter : |-s p| ≤ 2 * Real.sqrt p.delta := by
        rw [abs_neg, abs_of_pos (s_mem_Ioo p).1]
        nlinarith only [hs.2.1, hr]
      have hT : |T x| ≤ 6 * p.delta * |x + s p| := by
        have hh := centered_thermodynamicSlope_lipschitz p (-s p) x hcenter hxsmall
        simpa only [T, beta, hz, sub_zero, sub_neg_eq_add] using hh
      have hexp := actual_well_exp_derivatives p x hxopen
      have hE1 : |deriv E x| ≤ 6 * d * |x + s p| * E x := by
        rw [hexp.1.deriv, abs_mul, abs_mul, abs_neg, abs_of_pos hn,
          abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ n * (6 * p.delta * |x + s p|) * E x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hn.le) (Real.exp_pos _).le
          _ = _ := by dsimp only [d]; ring
      have hE2 : |deriv (deriv E) x| ≤
          (36 * d ^ 2 * (x + s p) ^ 2 + 6 * d) * E x := by
        rw [hexp.2.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        calc
          _ ≤ |n ^ 2 * (T x) ^ 2| + |n * Q x| := by
            change |n ^ 2 * (T x) ^ 2 - n * Q x| ≤ _
            simpa only [sub_eq_add_neg, abs_neg] using
              abs_add_le (n ^ 2 * (T x) ^ 2) (-(n * Q x))
          _ ≤ n ^ 2 * (6 * p.delta * |x + s p|) ^ 2 + n * (6 * p.delta) := by
            simp only [abs_mul, abs_pow, abs_of_pos hn]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hT 2) (sq_nonneg n))
              (mul_le_mul_of_nonneg_left hQ hn.le)
          _ = _ := by dsimp only [d]; rw [mul_pow, mul_pow, sq_abs]; ring
      have hχ0 : |χ x| ≤ 1 := by
        rw [abs_of_nonneg (hrange _).1]
        exact (hrange _).2
      have hχ1 : |deriv χ x| ≤ Cφ / r := (hscaled p x).1
      have hχ2 : |deriv (deriv χ) x| ≤ Cφ / p.delta := (hscaled p x).2
      have hformula := second_deriv_three_local A E χ (Ioo (-1 : ℝ) 1)
        isOpen_Ioo x hxopen
        (fun y hy => (actual_well_amplitude_derivatives y hy).1.differentiableAt)
        (fun y hy => (actual_well_exp_derivatives p y hy).1.differentiableAt)
        (fun y _ => hχdiff y) _ _ _ hamp.2 hexp.2 (hχdiff' x).hasDerivAt
      rw [← hamp.2.deriv, ← hexp.2.deriv] at hformula
      change deriv (deriv gW) x =
        deriv (deriv A) x * E x * χ x + 2 * deriv A x * deriv E x * χ x +
        2 * deriv A x * E x * deriv χ x + A x * deriv (deriv E) x * χ x +
        2 * A x * deriv E x * deriv χ x + A x * E x * deriv (deriv χ) x at hformula
      have h1 := abs_mul_three_bound _ _ _ _ _ _ hA2
        (le_refl |E x|) hχ0
      have h2 := abs_mul_three_bound _ _ _ _ _ _ hA1 hE1 hχ0
      have h3 := abs_mul_three_bound _ _ _ _ _ _ hA1
        (le_refl |E x|) hχ1
      have h4 := abs_mul_three_bound _ _ _ _ _ _ hA hE2 hχ0
      have h5 := abs_mul_three_bound _ _ _ _ _ _ hA hE1 hχ1
      have h6 := abs_mul_three_bound _ _ _ _ _ _ hA
        (le_refl |E x|) hχ2
      have hEP : 0 < E x := Real.exp_pos _
      rw [abs_of_pos hEP] at h1 h3 h6
      have hsum : |deriv (deriv gW) x| ≤
          (a0 + a1 * |x + s p| + a2 * (x + s p) ^ 2) * E x := by
        rw [hformula]
        have ht := abs_six_bound
          (deriv (deriv A) x * E x * χ x)
          (2 * deriv A x * deriv E x * χ x)
          (2 * deriv A x * E x * deriv χ x)
          (A x * deriv (deriv E) x * χ x)
          (2 * A x * deriv E x * deriv χ x)
          (A x * E x * deriv (deriv χ) x)
        have htwo2 : |2 * deriv A x * deriv E x * χ x| ≤
            2 * (8 * (6 * d * |x + s p| * E x) * 1) := by
          calc
            _ = 2 * |deriv A x * deriv E x * χ x| := by
              rw [show 2 * deriv A x * deriv E x * χ x =
                2 * (deriv A x * deriv E x * χ x) by ring, abs_mul]
              norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
        have htwo3 : |2 * deriv A x * E x * deriv χ x| ≤
            2 * (8 * E x * (Cφ / r)) := by
          calc
            _ = 2 * |deriv A x * E x * deriv χ x| := by
              rw [show 2 * deriv A x * E x * deriv χ x =
                2 * (deriv A x * E x * deriv χ x) by ring, abs_mul]
              norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
        have htwo5 : |2 * A x * deriv E x * deriv χ x| ≤
            2 * (2 * (6 * d * |x + s p| * E x) * (Cφ / r)) := by
          calc
            _ = 2 * |A x * deriv E x * deriv χ x| := by
              rw [show 2 * A x * deriv E x * deriv χ x =
                2 * (A x * deriv E x * deriv χ x) by ring, abs_mul]
              norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by norm_num)
        calc
          _ ≤ _ := ht
          _ ≤ 96 * E x * 1 + 2 * (8 * (6 * d * |x + s p| * E x) * 1) +
              2 * (8 * E x * (Cφ / r)) +
              2 * ((36 * d ^ 2 * (x + s p) ^ 2 + 6 * d) * E x) * 1 +
              2 * (2 * (6 * d * |x + s p| * E x) * (Cφ / r)) +
              2 * E x * (Cφ / p.delta) :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 htwo2)
              htwo3) h4) htwo5) h6
          _ = _ := by dsimp only [a0, a1, a2]; ring
      have henv : E x ≤ G x := by
        have hh := entropy_well_envelope p x hxopen.1.le hx0
        have hh' : E x ≤ Real.exp (-(d / 6) * (x + s p) ^ 2) := by
          simpa only [E, FP, beta, d, n] using hh
        have heq : -(d / 6) * (x + s p) ^ 2 =
            -(1 / 6 : ℝ) * (x + s p) ^ 2 / w p ^ 2 := by
          rw [hdinv]
          ring
        rw [heq] at hh'
        exact hh' 
      calc
        _ ≤ (a0 + a1 * |x + s p| + a2 * (x + s p) ^ 2) * G x :=
          hsum.trans (mul_le_mul_of_nonneg_left henv (by dsimp only [a0, a1, a2]; positivity))
        _ = J x := by dsimp only [J, P1, P2]; rw [sq_abs]; ring
    · have hstrict : r / 4 < |x + s p| := lt_of_not_ge hxs
      have hcont : Continuous (fun y : ℝ => |y + s p|) :=
        (continuous_id.add continuous_const).abs
      have hnear : ∀ᶠ y in 𝓝 x, r / 4 < |y + s p| :=
        hcont.continuousAt.eventually (Ioi_mem_nhds hstrict)
      have hlocal : gW =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
        filter_upwards [hnear] with y hy
        have hz : χ y = 0 := by
          apply hzero
          rw [abs_div, abs_of_pos hr]
          apply (le_div_iff₀ hr).2
          linarith only [hy]
        dsimp only [gW]
        rw [hz, mul_zero]
      have hconst : deriv (fun _ : ℝ => (0 : ℝ)) = (fun _ : ℝ => 0) := by
        funext y
        exact deriv_const y 0
      have hdd : deriv (deriv gW) x = 0 := by
        calc
          _ = deriv (deriv (fun _ : ℝ => (0 : ℝ))) x := hlocal.deriv.deriv_eq
          _ = 0 := by rw [hconst]; exact deriv_const x 0
      rw [hdd, abs_zero]
      exact hJnonneg x
  have h0 : Integrable G ∧ (∫ x : ℝ, G x) ≤ M * w p := by
    simpa only [sub_neg_eq_add, pow_zero, one_mul, zero_add, pow_one] using
      hmoment (-s p) (w p) hw 0 (by norm_num)
  have h1 : Integrable P1 ∧ (∫ x : ℝ, P1 x) ≤ M * w p ^ 2 := by
    simpa only [sub_neg_eq_add, pow_one] using hmoment (-s p) (w p) hw 1 (by norm_num)
  have h2 : Integrable P2 ∧ (∫ x : ℝ, P2 x) ≤ M * w p ^ 3 := by
    simpa only [sub_neg_eq_add] using hmoment (-s p) (w p) hw 2 (by norm_num)
  have hJ : Integrable J := ((h0.1.const_mul a0).add (h1.1.const_mul a1)).add (h2.1.const_mul a2)
  have hint : Integrable (fun x : ℝ => |deriv (deriv gW) x|) :=
    (actual_well_profile_regular_of_cutoff φ hφ hzero p hK).2.2.2
  have hscalar : a0 * w p + a1 * w p ^ 2 + a2 * w p ^ 3 ≤
      (276 + 42 * Cφ) / w p := by
    have hdw : d * w p = 1 / w p := by rw [hdinv]; field_simp [hw.ne'] <;> ring
    have hdw2 : d * w p ^ 2 = 1 := by rw [hdinv]; field_simp [hw.ne']
    have hd2w3 : d ^ 2 * w p ^ 3 = 1 / w p := by rw [hdinv]; field_simp [hw.ne'] <;> ring
    have hc0 : w p ≤ 1 / w p := (le_div_iff₀ hw).2 (by nlinarith only [hw21])
    have hc1 : w p / r ≤ 1 / w p :=
      (div_le_div_iff₀ hr hw).2 (by nlinarith only [hw2r])
    have hc2 : w p / p.delta ≤ 1 / w p :=
      (div_le_div_iff₀ p.delta_pos hw).2 (by nlinarith only [hwδ])
    have hc3 : (1 : ℝ) ≤ 1 / w p := (le_div_iff₀ hw).2 (by simpa using hw1)
    have hc4 : 1 / r ≤ 1 / w p := one_div_le_one_div_of_le hw hwr
    have hb0 := mul_le_mul_of_nonneg_left hc0 (by norm_num : (0 : ℝ) ≤ 96)
    have hb1 := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 16 * Cφ)
    have hb2 := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 2 * Cφ)
    have hb3 := mul_le_mul_of_nonneg_left hc3 (by norm_num : (0 : ℝ) ≤ 96)
    have hb4 := mul_le_mul_of_nonneg_left hc4 (by positivity : 0 ≤ 24 * Cφ)
    have heq : a0 * w p + a1 * w p ^ 2 + a2 * w p ^ 3 =
        96 * w p + 12 * (d * w p) + 16 * Cφ * (w p / r) +
        2 * Cφ * (w p / p.delta) + 96 * (d * w p ^ 2) +
        24 * Cφ * (d * w p ^ 2) / r + 72 * (d ^ 2 * w p ^ 3) := by
      dsimp only [a0, a1, a2]; ring
    rw [heq, hdw, hdw2, hd2w3]
    have htotal := add_le_add
      (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add hb0 (le_refl (12 * (1 / w p)))) hb1) hb2) hb3) hb4)
      (le_refl (72 * (1 / w p)))
    convert htotal using 1 <;> ring
  calc
    _ ≤ ∫ x : ℝ, J x := integral_mono hint hJ hpoint
    _ = a0 * (∫ x : ℝ, G x) + a1 * (∫ x : ℝ, P1 x) + a2 * (∫ x : ℝ, P2 x) := by
      have hi01 : (∫ x : ℝ, a0 * G x + a1 * P1 x) =
          a0 * (∫ x : ℝ, G x) + a1 * (∫ x : ℝ, P1 x) := by
        simpa only [Pi.add_apply, integral_const_mul] using
          integral_add (h0.1.const_mul a0) (h1.1.const_mul a1)
      have hi012 := integral_add ((h0.1.const_mul a0).add (h1.1.const_mul a1))
        (h2.1.const_mul a2)
      simpa only [Pi.add_apply, integral_const_mul, hi01] using hi012
    _ ≤ a0 * (M * w p) + a1 * (M * w p ^ 2) + a2 * (M * w p ^ 3) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0.2 (by dsimp only [a0]; positivity))
        (mul_le_mul_of_nonneg_left h1.2 (by dsimp only [a1]; positivity)))
        (mul_le_mul_of_nonneg_left h2.2 (by dsimp only [a2]; positivity))
    _ = M * (a0 * w p + a1 * w p ^ 2 + a2 * w p ^ 3) := by ring
    _ ≤ M * ((276 + 42 * Cφ) / w p) := mul_le_mul_of_nonneg_left hscalar hM.le
    _ ≤ (300 * (1 + Cφ) * M) / w p := by
      have hnumer : 276 + 42 * Cφ ≤ 300 * (1 + Cφ) := by linarith only [hCφ]
      have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnumer hw.le) hM.le
      convert hh using 1 <;> ring

/-- The literal well and saddle profiles have the source's common uniform
second-derivative cost, with one fixed cutoff chosen before all parameters. -/
theorem actual_profile_derivative_bounds :
    ∃ (φ : ℝ → ℝ) (C K0 : ℝ), 0 < C ∧ 1 ≤ K0 ∧
      ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
        let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
          Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
        let gS : ℝ → ℝ := fun x =>
          Real.cosh (beta p * x) * Real.exp ((p.N : ℝ) * FP x)
        (∀ x : ℝ, |deriv χ x| ≤ C / Real.sqrt p.delta ∧
          |deriv (deriv χ) x| ≤ C / p.delta) ∧
        ContDiff ℝ 2 gW ∧ HasCompactSupport gW ∧
        Function.support gW ⊆ Ioo (-1 : ℝ) 0 ∧
        Integrable (fun x : ℝ => |deriv (deriv gW) x|) ∧
        (∫ x : ℝ, |deriv (deriv gW) x|) ≤ C / w p ∧
        ContDiffOn ℝ 2 gS (Icc (position p i.val) 0) ∧
        IntervalIntegrable (fun x : ℝ => |deriv (deriv gS) x|)
          volume (position p i.val) 0 ∧
        (∫ x in position p i.val..0, |deriv (deriv gS) x|) ≤ C / w p := by
  obtain ⟨φ, Cφ, hCφ, hφ, hrange, hone, hzero, hbound, hscale⟩ :=
    actual_profile_scaled_cutoff_exists
  obtain ⟨Cw, hCw, hwell⟩ := actual_well_L1_of_cutoff φ Cφ hCφ hφ hrange hzero
    (fun p => (hscale p).2.2)
  obtain ⟨Cs, Ks, hCs, hKs, hsaddle⟩ := actual_saddle_profile_L1
  let C : ℝ := max Cφ (max Cw Cs)
  let K0 : ℝ := max 1 Ks
  have hφC : Cφ ≤ C := le_max_left _ _
  have hwC : Cw ≤ C := (le_max_left Cw Cs).trans (le_max_right Cφ (max Cw Cs))
  have hsC : Cs ≤ C := (le_max_right Cw Cs).trans (le_max_right Cφ (max Cw Cs))
  refine ⟨φ, C, K0, hCφ.trans_le hφC, le_max_left _ _, hφ, hrange, hone, hzero, ?_, ?_⟩
  · intro u
    exact ⟨(hbound u).1.trans hφC, (hbound u).2.trans hφC⟩
  · intro p i hp
    have hK : 1 ≤ K p := (le_max_left 1 Ks).trans hp
    have hKsP : Ks ≤ K p := (le_max_right 1 Ks).trans hp
    have hreg := actual_well_profile_regular_of_cutoff φ hφ hzero p hK
    have hwint := hwell p hK
    have hsreg := hsaddle p i hKsP
    refine ⟨?_, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2, ?_,
      hsreg.1, hsreg.2.1, ?_⟩
    · intro x
      exact ⟨((hscale p).2.2 x).1.trans
          (div_le_div_of_nonneg_right hφC (Real.sqrt_nonneg _)),
        ((hscale p).2.2 x).2.trans
          (div_le_div_of_nonneg_right hφC p.delta_pos.le)⟩
    · exact hwint.trans (div_le_div_of_nonneg_right hwC (w_pos p).le)
    · exact hsreg.2.2.trans (div_le_div_of_nonneg_right hsC (w_pos p).le)

/-- Second-order midpoint quadrature for the actual entropy saddle profile on
exactly the original one-sided edge cells, including the final cell ending at zero. -/
theorem actual_saddle_midpoint_error :
    ∃ (C K0 : ℝ), 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let gS : ℝ → ℝ := fun x =>
          Real.cosh (beta p * x) * Real.exp ((p.N : ℝ) * FP x)
        |(∫ x in position p i.val..0, gS x) -
          h p * (∑ k ∈ Finset.Ico i.val.val (b p),
            gS (CurieWeiss.edgeMidpoint p.N k))| ≤
          C / ((p.N : ℝ) ^ 2 * w p) := by
  obtain ⟨Cs, K0, hCs, hK0, hsaddle⟩ := actual_saddle_profile_L1
  refine ⟨Cs / 2, K0, div_pos hCs (by norm_num), hK0, ?_⟩
  intro p i hp
  have hK : 1 ≤ K p := hK0.trans hp
  let n : ℝ := p.N
  let β : ℝ := beta p
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential β
  let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope β
  let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - β
  let E : ℝ → ℝ := fun y => Real.exp (n * FP y)
  let gS : ℝ → ℝ := fun y => Real.cosh (β * y) * E y
  let D : ℝ → ℝ := fun y =>
    (β ^ 2 * Real.cosh (β * y) +
      2 * β * n * Real.sinh (β * y) * T y +
      n * Real.cosh (β * y) * Q y +
      n ^ 2 * Real.cosh (β * y) * (T y) ^ 2) * E y
  change |(∫ x in position p i.val..0, gS x) -
      h p * (∑ k ∈ Finset.Ico i.val.val (b p),
        gS (CurieWeiss.edgeMidpoint p.N k))| ≤
      (Cs / 2) / ((p.N : ℝ) ^ 2 * w p)
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast p.N_pos
  have hw : 0 < w p := w_pos p
  have hwindow : Icc (position p i.val) 0 ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    have hi := (initial_position_sqrt_bounds p hK i).1
    have hyabs : |y| ≤ 2 * Real.sqrt p.delta :=
      abs_le.mpr ⟨(abs_le.mp hi).1.trans hy.1,
        hy.2.trans (by positivity)⟩
    exact (centered_thermodynamicSlope_derivative_bounds p y hyabs).1
  have hg (y : ℝ) (hy : y ∈ Icc (position p i.val) 0) :
      HasDerivAt gS (deriv gS y) y := by
    have hd := (actual_saddle_profile_derivatives p y (hwindow hy)).1
    exact hd.congr_deriv hd.deriv.symm
  have hdg (y : ℝ) (hy : y ∈ Icc (position p i.val) 0) :
      HasDerivAt (deriv gS) (deriv (deriv gS) y) y := by
    have hd := (actual_saddle_profile_derivatives p y (hwindow hy)).2
    exact hd.congr_deriv hd.deriv.symm
  have hD : ContinuousOn D (Icc (position p i.val) 0) := by
    intro y hy
    have hyopen := hwindow hy
    have hp : 0 < 1 + y := by linarith only [hyopen.1]
    have hm : 0 < 1 - y := by linarith only [hyopen.2]
    have hden : 1 - y ^ 2 ≠ 0 := ne_of_gt (by nlinarith only [mul_pos hp hm])
    have hF : ContinuousAt FP y :=
      (CurieWeiss.hasDerivAt_entropyPotential β y hyopen).continuousAt
    have hT : ContinuousAt T y := by
      exact ((CurieWeiss.hasDerivAt_artanh_exact y hyopen).sub
        ((hasDerivAt_id y).const_mul β)).continuousAt
    have hQ : ContinuousAt Q y :=
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hden).sub
        continuousAt_const
    have hA : ContinuousAt (fun z : ℝ => Real.cosh (β * z)) y :=
      Real.continuous_cosh.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have hB : ContinuousAt (fun z : ℝ => Real.sinh (β * z)) y :=
      Real.continuous_sinh.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have hE : ContinuousAt E y :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hF)
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt
      (fun z : ℝ =>
        (β ^ 2 * Real.cosh (β * z) +
          2 * β * n * Real.sinh (β * z) * T z +
          n * Real.cosh (β * z) * Q z +
          n ^ 2 * Real.cosh (β * z) * (T z) ^ 2) * E z) y
    exact ((((continuousAt_const.mul hA).add
      ((continuousAt_const.mul hB).mul hT)).add
      ((continuousAt_const.mul hA).mul hQ)).add
      ((continuousAt_const.mul hA).mul (hT.pow 2))).mul hE
  have heq (y : ℝ) (hy : y ∈ Icc (position p i.val) 0) :
      deriv (deriv gS) y = D y :=
    (actual_saddle_profile_derivatives p y (hwindow hy)).2.deriv
  have hddg : ContinuousOn (deriv (deriv gS)) (Icc (position p i.val) 0) :=
    hD.congr heq
  have hi : i.val.val ≤ p.N / 2 := (initial_lt_b p i hK).le
  have hquad := CurieWeiss.curieWeiss_midpoint_error_L1
    gS (deriv gS) (deriv (deriv gS)) p.N i.val.val p.N_pos p.N_even hi hg hdg hddg
  have hcost := (hsaddle p i hp).2.2
  calc
    _ ≤ (1 / (2 * (p.N : ℝ) ^ 2)) *
        (∫ x in position p i.val..0, |deriv (deriv gS) x|) := by
      simpa only [h, b, position] using hquad
    _ ≤ (1 / (2 * (p.N : ℝ) ^ 2)) * (Cs / w p) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (Cs / 2) / ((p.N : ℝ) ^ 2 * w p) := by
      field_simp [hn.ne', hw.ne'] <;> ring

/-- Whole-cell midpoint quadrature for the actual cutoff entropy well profile.
The full state grid is used before its zero nonnegative-coordinate terms are removed. -/
theorem actual_well_midpoint_error :
    ∃ (φ : ℝ → ℝ) (C K0 : ℝ), 0 < C ∧ 1 ≤ K0 ∧
      ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ p : Parameters, K0 ≤ K p →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
        let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
          Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
        |(∫ x : ℝ, gW x) -
          h p * (∑ k ∈ Finset.range (b p), gW (CurieWeiss.magnetization p.N k))| ≤
          C / ((p.N : ℝ) ^ 2 * w p) := by
  obtain ⟨φ, C, K0, hC, hK0, hφ, hrange, hone, hzero, hφbound, hprofiles⟩ :=
    actual_profile_derivative_bounds
  refine ⟨φ, C, K0, hC, hK0, hφ, hrange, hone, hzero, hφbound, ?_⟩
  intro p hp
  obtain ⟨i⟩ := initial_nonempty p
  obtain ⟨hχbound, hG, hcompact, hsupport, hint, hL1, hS, hSint, hSL1⟩ :=
    hprofiles p i hp
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
  let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
    Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
  let X : ℕ → ℝ := fun k => CurieWeiss.magnetization p.N k - h p / 2
  change |(∫ x : ℝ, gW x) -
      h p * (∑ k ∈ Finset.range (b p), gW (CurieWeiss.magnetization p.N k))| ≤
      C / ((p.N : ℝ) ^ 2 * w p)
  have hK : 1 ≤ K p := hK0.trans hp
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hh : 0 < h p := div_pos (by norm_num) hn
  have hw : 0 < w p := w_pos p
  have hXmono : Monotone X := by
    intro k l hkl
    exact sub_le_sub_right (CurieWeiss.magnetization_monotone p.N p.N_pos hkl) _
  have hXstep (k : ℕ) (_hk : k ∈ Finset.Ico 0 (p.N + 1)) :
      X (k + 1) - X k = h p := by
    calc
      _ = CurieWeiss.magnetization p.N (k + 1) - CurieWeiss.magnetization p.N k := by
        dsimp only [X]; ring
      _ = h p := CurieWeiss.magnetization_step p.N k
  have hcenter (k : ℕ) :
      (X k + X (k + 1)) / 2 = CurieWeiss.magnetization p.N k := by
    have hs := CurieWeiss.magnetization_step p.N k
    change CurieWeiss.magnetization p.N (k + 1) - CurieWeiss.magnetization p.N k = h p at hs
    dsimp only [X]
    linarith only [hs]
  have hX0 : X 0 = -1 - h p / 2 := by
    dsimp only [X, CurieWeiss.magnetization]
    norm_num
  have hXN : X (p.N + 1) = 1 + h p / 2 := by
    dsimp only [X, CurieWeiss.magnetization, h]
    push_cast
    field_simp [hn.ne'] <;> ring
  have hXle : X 0 ≤ X (p.N + 1) := hXmono (Nat.zero_le _)
  have hsupportX : Function.support gW ⊆ Ioc (X 0) (X (p.N + 1)) := by
    intro x hx
    have hphys := hsupport hx
    rw [hX0, hXN]
    constructor <;> linarith only [hphys.1, hphys.2, hh]
  have hintegral : (∫ x in X 0..X (p.N + 1), gW x) = ∫ x : ℝ, gW x :=
    intervalIntegral.integral_eq_integral_of_support_subset hsupportX
  have hGdiff : Differentiable ℝ gW := hG.differentiable (by norm_num)
  have hDG : ContDiff ℝ 1 (deriv gW) := hG.deriv'
  have hDGdiff : Differentiable ℝ (deriv gW) := hDG.differentiable_one
  have hDDG : Continuous (deriv (deriv gW)) := hDG.continuous_deriv_one
  have hquad := CurieWeiss.midpoint_grid_error_L1
    gW (deriv gW) (deriv (deriv gW)) X 0 (p.N + 1) (h p)
    (Nat.zero_le _) hXmono hXstep
    (fun y _ => (hGdiff y).hasDerivAt)
    (fun y _ => (hDGdiff y).hasDerivAt) hDDG.continuousOn
  have hsumcenter :
      (∑ k ∈ Finset.Ico 0 (p.N + 1), gW ((X k + X (k + 1)) / 2)) =
      ∑ k ∈ Finset.range (p.N + 1), gW (CurieWeiss.magnetization p.N k) := by
    rw [← Finset.range_eq_Ico]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [hcenter]
  have hgridzero (k : ℕ) (hk : b p ≤ k) : gW (CurieWeiss.magnetization p.N k) = 0 := by
    have hmag : 0 ≤ CurieWeiss.magnetization p.N k := by
      have hmono := CurieWeiss.magnetization_monotone p.N p.N_pos hk
      change CurieWeiss.magnetization p.N (p.N / 2) ≤ CurieWeiss.magnetization p.N k at hmono
      rw [CurieWeiss.magnetization_half_even p.N p.N_pos p.N_even] at hmono
      exact hmono
    by_contra hne
    have hphys := hsupport (show CurieWeiss.magnetization p.N k ∈ Function.support gW from hne)
    exact (not_lt_of_ge hmag) hphys.2
  have hsumreduce :
      (∑ k ∈ Finset.range (p.N + 1), gW (CurieWeiss.magnetization p.N k)) =
      ∑ k ∈ Finset.range (b p), gW (CurieWeiss.magnetization p.N k) := by
    symm
    apply Finset.sum_subset
      (Finset.range_mono ((Nat.div_le_self p.N 2).trans (Nat.le_succ p.N)))
    intro k _hk hknot
    apply hgridzero
    exact Nat.le_of_not_gt (by simpa only [Finset.mem_range, b] using hknot)
  have hddcost :
      (∫ x in X 0..X (p.N + 1), |deriv (deriv gW) x|) ≤ C / w p := by
    calc
      _ = ∫ x in Ioc (X 0) (X (p.N + 1)), |deriv (deriv gW) x| :=
        intervalIntegral.integral_of_le hXle
      _ ≤ ∫ x : ℝ, |deriv (deriv gW) x| :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall (fun x => abs_nonneg _))
      _ ≤ C / w p := hL1
  calc
    _ ≤ h p ^ 2 / 8 * (∫ x in X 0..X (p.N + 1), |deriv (deriv gW) x|) := by
      simpa only [hintegral, hsumcenter, hsumreduce] using hquad
    _ ≤ h p ^ 2 / 8 * (C / w p) :=
      mul_le_mul_of_nonneg_left hddcost (by positivity)
    _ = (C / ((p.N : ℝ) ^ 2 * w p)) / 2 := by
      dsimp only [h]
      field_simp [hn.ne', hw.ne'] <;> ring
    _ ≤ C / ((p.N : ℝ) ^ 2 * w p) := half_le_self (by positivity)

/-- Actual cutoff loss on the bounded-amplitude part of the physical well.
The endpoint region is deliberately a separate source obligation. -/
private theorem actual_well_cutoff_near_tail_of_cutoff
    (φ : ℝ → ℝ) (hrange : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1)
    (hone : ∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1)
    (p : Parameters) (x : ℝ) (hx : x ∈ Icc (-1 / 2 : ℝ) 0) :
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let A : ℝ := (Real.sqrt (1 - x ^ 2))⁻¹
    let E : ℝ := Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
    let χ : ℝ := φ ((x + s p) / Real.sqrt p.delta)
    |A * E - A * E * χ| ≤
      2 * Real.exp (-K p / 768) *
        Real.exp (-((p.N : ℝ) * p.delta / 12) * (x + s p) ^ 2) := by
  let r : ℝ := Real.sqrt p.delta
  let n : ℝ := p.N
  let d : ℝ := n * p.delta
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let A : ℝ := (Real.sqrt (1 - x ^ 2))⁻¹
  let E : ℝ := Real.exp (-(n * (FP x - FP (s p))))
  let χ : ℝ := φ ((x + s p) / r)
  change |A * E - A * E * χ| ≤
    2 * Real.exp (-K p / 768) * Real.exp (-(d / 12) * (x + s p) ^ 2)
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast p.N_pos
  have hr : 0 < r := Real.sqrt_pos.mpr p.delta_pos
  have hr2 : r ^ 2 = p.delta := Real.sq_sqrt p.delta_pos.le
  have hd : 0 < d := mul_pos hn p.delta_pos
  by_cases hnear : |x + s p| ≤ r / 8
  · have hχone : χ = 1 := by
      apply hone
      rw [abs_div, abs_of_pos hr]
      apply (div_le_iff₀ hr).2
      linarith only [hnear]
    rw [hχone, mul_one, sub_self, abs_zero]
    positivity
  · have hfar : r / 8 ≤ |x + s p| := (lt_of_not_ge hnear).le
    have hz2 : p.delta / 64 ≤ (x + s p) ^ 2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ r / 8) hfar 2
      rw [div_pow, hr2, sq_abs] at hh
      norm_num at hh
      exact hh
    have hgap : K p / 768 ≤ d / 12 * (x + s p) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ d / 12)
      convert hh using 1 <;> dsimp only [K, d, n] <;> ring
    have hsplit : Real.exp (-(d / 6) * (x + s p) ^ 2) ≤
        Real.exp (-K p / 768) * Real.exp (-(d / 12) * (x + s p) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hgap]
    have henv : E ≤ Real.exp (-(d / 6) * (x + s p) ^ 2) := by
      have hh := entropy_well_envelope p x (by linarith only [hx.1]) hx.2
      simpa only [E, FP, beta, d, n] using hh
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx.1, hx.2]
    have hden : 0 < 1 - x ^ 2 := by linarith only [hx2]
    let R : ℝ := Real.sqrt (1 - x ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hden
    have hRsq : R ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hden.le
    have hRhalf : 1 / 2 ≤ R := by nlinarith only [hRsq, hR, hx2]
    have hApos : 0 < A := inv_pos.mpr hR
    have hA : A ≤ 2 := by
      change R⁻¹ ≤ 2
      rw [← one_div R]
      exact (div_le_iff₀ hR).2 (by nlinarith only [hRhalf])
    have hEP : 0 < E := Real.exp_pos _
    have hχ0 : 0 ≤ χ := (hrange _).1
    have hχ1 : χ ≤ 1 := (hrange _).2
    have hcut0 : 0 ≤ 1 - χ := sub_nonneg.mpr hχ1
    have hcut1 : 1 - χ ≤ 1 := by linarith only [hχ0]
    calc
      _ = A * E * (1 - χ) := by
        rw [show A * E - A * E * χ = A * E * (1 - χ) by ring,
          abs_of_nonneg (mul_nonneg (mul_nonneg hApos.le hEP.le) hcut0)]
      _ ≤ 2 * E * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA hEP.le) hcut1 hcut0
          (mul_nonneg (by norm_num) hEP.le)
      _ ≤ 2 * (Real.exp (-K p / 768) * Real.exp (-(d / 12) * (x + s p) ^ 2)) := by
        have hh := mul_le_mul_of_nonneg_left (henv.trans hsplit) (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [mul_one] using hh
      _ = _ := by ring

/-- A genuine fixed cutoff has an exponentially small actual entropy-profile
loss on [-1/2,0], before endpoint or state-weight comparisons are invoked. -/
theorem actual_well_cutoff_near_tail :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ (p : Parameters) (x : ℝ), x ∈ Icc (-1 / 2 : ℝ) 0 →
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let A : ℝ := (Real.sqrt (1 - x ^ 2))⁻¹
        let E : ℝ := Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
        let χ : ℝ := φ ((x + s p) / Real.sqrt p.delta)
        |A * E - A * E * χ| ≤
          2 * Real.exp (-K p / 768) *
            Real.exp (-((p.N : ℝ) * p.delta / 12) * (x + s p) ^ 2) := by
  obtain ⟨φ, C, hC, hφ, hrange, hone, hzero, hbound⟩ := actual_profile_fixed_cutoff_exists
  exact ⟨φ, C, hC, hφ, hrange, hone, hzero, hbound,
    fun p x hx => actual_well_cutoff_near_tail_of_cutoff φ hrange hone p x hx⟩

/-- Actual integral cutoff loss on the bounded-amplitude physical near-well region.
This does not assert the separate reflecting-endpoint or chain-weight tails. -/
theorem actual_well_cutoff_near_integral :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ p : Parameters,
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
        let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
        let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
        IntervalIntegrable (fun x => |A x * E x - A x * E x * χ x|)
          volume (-1 / 2) 0 ∧
        (∫ x in (-1 / 2 : ℝ)..0, |A x * E x - A x * E x * χ x|) ≤
          C * w p * Real.exp (-K p / 768) := by
  obtain ⟨φ, Cφ, hCφ, hφ, hrange, hone, hzero, hbound⟩ := actual_profile_fixed_cutoff_exists
  obtain ⟨M, hM, hmoment⟩ := gaussian_moments_upto_four (1 / 12) (by norm_num)
  let C : ℝ := max Cφ (2 * M)
  have hφC : Cφ ≤ C := le_max_left _ _
  have hMC : 2 * M ≤ C := le_max_right _ _
  refine ⟨φ, C, hCφ.trans_le hφC, hφ, hrange, hone, hzero, ?_, ?_⟩
  · intro u
    exact ⟨(hbound u).1.trans hφC, (hbound u).2.trans hφC⟩
  · intro p
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
    let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
    let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
    let f : ℝ → ℝ := fun x => |A x * E x - A x * E x * χ x|
    let G : ℝ → ℝ := fun x => Real.exp (-(1 / 12 : ℝ) * (x + s p) ^ 2 / w p ^ 2)
    let J : ℝ → ℝ := fun x => 2 * Real.exp (-K p / 768) * G x
    change IntervalIntegrable f volume (-1 / 2) 0 ∧
      (∫ x in (-1 / 2 : ℝ)..0, f x) ≤ C * w p * Real.exp (-K p / 768)
    have hw : 0 < w p := w_pos p
    have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
    have hd : 0 < (p.N : ℝ) * p.delta := mul_pos hn p.delta_pos
    have hw2 : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
      dsimp only [w]
      rw [one_div_pow, Real.sq_sqrt hd.le]
    have hdinv : (p.N : ℝ) * p.delta = 1 / w p ^ 2 := by
      apply (eq_div_iff (pow_ne_zero 2 hw.ne')).2
      rw [hw2]
      field_simp [hd.ne', p.delta_pos.ne']
    have hχcont : Continuous χ :=
      hφ.continuous.comp ((continuous_id.add continuous_const).div_const _)
    have hcontinuous : ContinuousOn f (Icc (-1 / 2 : ℝ) 0) := by
      intro x hx
      have hxopen : x ∈ Ioo (-1 : ℝ) 1 := by
        constructor <;> linarith only [hx.1, hx.2]
      have hA : ContinuousAt A x := (actual_well_amplitude_derivatives x hxopen).1.continuousAt
      have hE : ContinuousAt E x := (actual_well_exp_derivatives p x hxopen).1.continuousAt
      exact ((hA.mul hE).sub ((hA.mul hE).mul hχcont.continuousAt)).abs.continuousWithinAt
    have hab : (-1 / 2 : ℝ) ≤ 0 := by norm_num
    have hint : IntervalIntegrable f volume (-1 / 2) 0 :=
      ContinuousOn.intervalIntegrable_of_Icc hab hcontinuous
    have hpoint (x : ℝ) (hx : x ∈ Icc (-1 / 2 : ℝ) 0) : f x ≤ J x := by
      have hh := actual_well_cutoff_near_tail_of_cutoff φ hrange hone p x hx
      have heq : -((p.N : ℝ) * p.delta / 12) * (x + s p) ^ 2 =
          -(1 / 12 : ℝ) * (x + s p) ^ 2 / w p ^ 2 := by
        rw [hdinv]
        ring
      simpa only [f, A, E, FP, χ, J, G, heq] using hh
    have hG : Integrable G ∧ (∫ x : ℝ, G x) ≤ M * w p := by
      simpa only [sub_neg_eq_add, pow_zero, one_mul, zero_add, pow_one] using
        hmoment (-s p) (w p) hw 0 (by norm_num)
    have hJ : Integrable J := hG.1.const_mul (2 * Real.exp (-K p / 768))
    have hJnonneg (x : ℝ) : 0 ≤ J x := by dsimp only [J, G]; positivity
    refine ⟨hint, ?_⟩
    calc
      _ ≤ ∫ x in (-1 / 2 : ℝ)..0, J x :=
        intervalIntegral.integral_mono_on hab hint hJ.intervalIntegrable hpoint
      _ = ∫ x in Ioc (-1 / 2 : ℝ) 0, J x := intervalIntegral.integral_of_le hab
      _ ≤ ∫ x : ℝ, J x := setIntegral_le_integral hJ (Filter.Eventually.of_forall hJnonneg)
      _ = 2 * Real.exp (-K p / 768) * (∫ x : ℝ, G x) := integral_const_mul _ _
      _ ≤ 2 * Real.exp (-K p / 768) * (M * w p) :=
        mul_le_mul_of_nonneg_left hG.2 (by positivity)
      _ = (2 * M) * (w p * Real.exp (-K p / 768)) := by ring
      _ ≤ C * (w p * Real.exp (-K p / 768)) :=
        mul_le_mul_of_nonneg_right hMC (by positivity)
      _ = C * w p * Real.exp (-K p / 768) := by ring

/-- The actual inverse-square-root entropy amplitude is integrable at the
reflecting endpoint, with a numerical uniform integral bound. -/
theorem actual_well_endpoint_amplitude_integrable :
    let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
    IntervalIntegrable A volume (-1) (-1 / 2) ∧
      (∫ x in (-1 : ℝ)..(-1 / 2), A x) ≤ 2 := by
  let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
  let B : ℝ → ℝ := fun x => (x + 1) ^ (-1 / 2 : ℝ)
  change IntervalIntegrable A volume (-1) (-1 / 2) ∧
    (∫ x in (-1 : ℝ)..(-1 / 2), A x) ≤ 2
  have hab : (-1 : ℝ) ≤ -1 / 2 := by norm_num
  have hBint : IntervalIntegrable B volume (-1) (-1 / 2) := by
    have hh : IntervalIntegrable (fun y : ℝ => y ^ (-1 / 2 : ℝ)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    convert hh.comp_add_right 1 using 1 <;> norm_num
  have hAmeas : Measurable A :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).measurable.inv
  have hAnonneg (x : ℝ) : 0 ≤ A x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpoint (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) (-1 / 2)) : A x ≤ B x := by
    by_cases hxe : x = -1
    · subst x
      norm_num [A, B]
    · have hxp : 0 < x + 1 := by
        have hh : (-1 : ℝ) < x := (lt_or_eq_of_le hx.1).resolve_right (Ne.symm hxe)
        linarith only [hh]
      have hpoly : x + 1 ≤ 1 - x ^ 2 := by
        have hh := mul_nonpos_of_nonpos_of_nonneg
          (show x ≤ 0 by linarith only [hx.2]) hxp.le
        nlinarith only [hh]
      have hden : 0 < 1 - x ^ 2 := hxp.trans_le hpoly
      have hB : B x = (Real.sqrt (x + 1))⁻¹ := by
        dsimp only [B]
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg hxp.le, ← Real.sqrt_eq_rpow]
      calc
        A x = 1 / Real.sqrt (1 - x ^ 2) := by dsimp only [A]; rw [one_div]
        _ ≤ 1 / Real.sqrt (x + 1) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hxp) (Real.sqrt_le_sqrt hpoly)
        _ = B x := by rw [hB, one_div]
  have hae : (fun x => ‖A x‖) ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) (-1 / 2))] B := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hAnonneg x)]
    exact hpoint x ⟨hx.1.le, hx.2⟩
  have hAint : IntervalIntegrable A volume (-1) (-1 / 2) :=
    hBint.mono_fun' hAmeas.aestronglyMeasurable hae
  have hBcost : (∫ x in (-1 : ℝ)..(-1 / 2), B x) ≤ 2 := by
    have hprimitive : ∀ x ∈ Ioo (-1 : ℝ) (-1 / 2),
        HasDerivAt (fun y : ℝ => 2 * Real.sqrt (y + 1)) (B x) x := by
      intro x hx
      have hxp : 0 < x + 1 := by linarith only [hx.1]
      have hroot : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr hxp
      apply ((((hasDerivAt_id x).add_const 1).sqrt hxp.ne').const_mul 2).congr_deriv
      change 2 * (1 / (2 * Real.sqrt (x + 1))) = (x + 1) ^ (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hxp.le, ← Real.sqrt_eq_rpow]
      field_simp [hroot.ne'] <;> ring
    have hcont : ContinuousOn (fun y : ℝ => 2 * Real.sqrt (y + 1))
        (Icc (-1 : ℝ) (-1 / 2)) :=
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_id.add continuous_const))).continuousOn
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hab hcont hprimitive hBint
    calc
      _ = 2 * Real.sqrt ((-1 / 2 : ℝ) + 1) - 2 * Real.sqrt ((-1 : ℝ) + 1) := hFTC
      _ = 2 * Real.sqrt (1 / 2 : ℝ) := by norm_num
      _ ≤ 2 := by
        have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        have hp := Real.sqrt_nonneg (1 / 2 : ℝ)
        nlinarith only [hs, hp]
  exact ⟨hAint, (intervalIntegral.integral_mono_on hab hAint hBint hpoint).trans hBcost⟩

private theorem actual_well_endpoint_cutoff_of_cutoff
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hrange : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) (p : Parameters) :
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
    let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
    let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
    IntervalIntegrable (fun x => |A x * E x - A x * E x * χ x|)
      volume (-1) (-1 / 2) ∧
    (∫ x in (-1 : ℝ)..(-1 / 2), |A x * E x - A x * E x * χ x|) ≤
      2 * Real.exp (-((p.N : ℝ) / 300)) := by
  let n : ℝ := p.N
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
  let E : ℝ → ℝ := fun x => Real.exp (-(n * (FP x - FP (s p))))
  let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
  let f : ℝ → ℝ := fun x => |A x * E x - A x * E x * χ x|
  let t : ℝ := Real.exp (-(n / 300))
  let J : ℝ → ℝ := fun x => t * A x
  change IntervalIntegrable f volume (-1) (-1 / 2) ∧
    (∫ x in (-1 : ℝ)..(-1 / 2), f x) ≤ 2 * t
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast p.N_pos
  have ht : 0 < t := Real.exp_pos _
  have hab : (-1 : ℝ) ≤ -1 / 2 := by norm_num
  have hAnonneg (x : ℝ) : 0 ≤ A x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hAmeas : Measurable A :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).measurable.inv
  have hFmeas : Measurable FP := by
    change Measurable (fun y : ℝ =>
      ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2 -
        beta p * y ^ 2 / 2)
    fun_prop
  have hEmeas : Measurable E :=
    Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hFmeas.sub measurable_const)).neg)
  have hχmeas : Measurable χ :=
    (hφ.continuous.comp ((continuous_id.add continuous_const).div_const _)).measurable
  have hfmeas : Measurable f :=
    continuous_abs.measurable.comp
      ((hAmeas.mul hEmeas).sub ((hAmeas.mul hEmeas).mul hχmeas))
  have hpoint (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) (-1 / 2)) : f x ≤ J x := by
    have hgap : 1 / 300 ≤ FP x - FP (s p) := by
      simpa only [FP, beta] using entropy_remote_gap p x hx.1 hx.2
    have hEbound : E x ≤ t := by
      apply Real.exp_le_exp.mpr
      change -(n * (FP x - FP (s p))) ≤ -(n / 300)
      have hh := mul_le_mul_of_nonneg_left hgap hn.le
      linarith only [hh]
    have hχ0 : 0 ≤ χ x := (hrange _).1
    have hχ1 : χ x ≤ 1 := (hrange _).2
    have hcut0 : 0 ≤ 1 - χ x := sub_nonneg.mpr hχ1
    have hcut1 : 1 - χ x ≤ 1 := by linarith only [hχ0]
    have hEP : 0 < E x := Real.exp_pos _
    calc
      _ = A x * E x * (1 - χ x) := by
        change |A x * E x - A x * E x * χ x| = A x * E x * (1 - χ x)
        rw [show A x * E x - A x * E x * χ x = A x * E x * (1 - χ x) by ring,
          abs_of_nonneg (mul_nonneg (mul_nonneg (hAnonneg x) hEP.le) hcut0)]
      _ ≤ A x * E x * 1 :=
        mul_le_mul_of_nonneg_left hcut1 (mul_nonneg (hAnonneg x) hEP.le)
      _ ≤ A x * t := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hEbound (hAnonneg x)
      _ = J x := by dsimp only [J]; ring
  have hAdata := actual_well_endpoint_amplitude_integrable
  have hJint : IntervalIntegrable J volume (-1) (-1 / 2) := hAdata.1.const_mul t
  have hae : (fun x => ‖f x‖) ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) (-1 / 2))] J := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hpoint x ⟨hx.1.le, hx.2⟩
  have hfint : IntervalIntegrable f volume (-1) (-1 / 2) :=
    hJint.mono_fun' hfmeas.aestronglyMeasurable hae
  refine ⟨hfint, ?_⟩
  calc
    _ ≤ ∫ x in (-1 : ℝ)..(-1 / 2), J x :=
      intervalIntegral.integral_mono_on hab hfint hJint hpoint
    _ = t * (∫ x in (-1 : ℝ)..(-1 / 2), A x) := intervalIntegral.integral_const_mul _ _
    _ ≤ t * 2 := mul_le_mul_of_nonneg_left hAdata.2 ht.le
    _ = 2 * t := by ring

/-- Actual entropy cutoff loss at the reflecting-endpoint side, before the
separate conversion of the exponential into width-normalized barrier decay. -/
theorem actual_well_endpoint_cutoff_loss :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ φ ∧
      (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) ∧
      (∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) ∧
      (∀ u : ℝ, |deriv φ u| ≤ C ∧ |deriv (deriv φ) u| ≤ C) ∧
      ∀ p : Parameters,
        let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
        let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
        let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
        let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
        IntervalIntegrable (fun x => |A x * E x - A x * E x * χ x|)
          volume (-1) (-1 / 2) ∧
        (∫ x in (-1 : ℝ)..(-1 / 2), |A x * E x - A x * E x * χ x|) ≤
          2 * Real.exp (-((p.N : ℝ) / 300)) := by
  obtain ⟨φ, C, hC, hφ, hrange, hone, hzero, hbound⟩ := actual_profile_fixed_cutoff_exists
  exact ⟨φ, C, hC, hφ, hrange, hone, hzero, hbound,
    fun p => actual_well_endpoint_cutoff_of_cutoff φ hφ hrange p⟩

/-- Near-region integration for an arbitrary genuine fixed source cutoff. -/
private theorem actual_well_cutoff_near_integral_of_cutoff
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hrange : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1)
    (hone : ∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters,
      let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
      let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
      let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
      let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
      IntervalIntegrable (fun x => |A x * E x - A x * E x * χ x|)
        volume (-1 / 2) 0 ∧
      (∫ x in (-1 / 2 : ℝ)..0, |A x * E x - A x * E x * χ x|) ≤
        C * w p * Real.exp (-K p / 768) := by
  obtain ⟨M, hM, hmoment⟩ := gaussian_moments_upto_four (1 / 12) (by norm_num)
  let C : ℝ := 2 * M
  have hMC : 2 * M ≤ C := le_rfl
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro p
  let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
  let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
  let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
  let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
  let f : ℝ → ℝ := fun x => |A x * E x - A x * E x * χ x|
  let G : ℝ → ℝ := fun x => Real.exp (-(1 / 12 : ℝ) * (x + s p) ^ 2 / w p ^ 2)
  let J : ℝ → ℝ := fun x => 2 * Real.exp (-K p / 768) * G x
  change IntervalIntegrable f volume (-1 / 2) 0 ∧
    (∫ x in (-1 / 2 : ℝ)..0, f x) ≤ C * w p * Real.exp (-K p / 768)
  have hw : 0 < w p := w_pos p
  have hn : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hd : 0 < (p.N : ℝ) * p.delta := mul_pos hn p.delta_pos
  have hw2 : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
    dsimp only [w]
    rw [one_div_pow, Real.sq_sqrt hd.le]
  have hdinv : (p.N : ℝ) * p.delta = 1 / w p ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hw.ne')).2
    rw [hw2]
    field_simp [hd.ne', p.delta_pos.ne']
  have hχcont : Continuous χ :=
    hφ.continuous.comp ((continuous_id.add continuous_const).div_const _)
  have hcontinuous : ContinuousOn f (Icc (-1 / 2 : ℝ) 0) := by
    intro x hx
    have hxopen : x ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> linarith only [hx.1, hx.2]
    have hA : ContinuousAt A x := (actual_well_amplitude_derivatives x hxopen).1.continuousAt
    have hE : ContinuousAt E x := (actual_well_exp_derivatives p x hxopen).1.continuousAt
    exact ((hA.mul hE).sub ((hA.mul hE).mul hχcont.continuousAt)).abs.continuousWithinAt
  have hab : (-1 / 2 : ℝ) ≤ 0 := by norm_num
  have hint : IntervalIntegrable f volume (-1 / 2) 0 :=
    ContinuousOn.intervalIntegrable_of_Icc hab hcontinuous
  have hpoint (x : ℝ) (hx : x ∈ Icc (-1 / 2 : ℝ) 0) : f x ≤ J x := by
    have hh := actual_well_cutoff_near_tail_of_cutoff φ hrange hone p x hx
    have heq : -((p.N : ℝ) * p.delta / 12) * (x + s p) ^ 2 =
        -(1 / 12 : ℝ) * (x + s p) ^ 2 / w p ^ 2 := by
      rw [hdinv]
      ring
    simpa only [f, A, E, FP, χ, J, G, heq] using hh
  have hG : Integrable G ∧ (∫ x : ℝ, G x) ≤ M * w p := by
    simpa only [sub_neg_eq_add, pow_zero, one_mul, zero_add, pow_one] using
      hmoment (-s p) (w p) hw 0 (by norm_num)
  have hJ : Integrable J := hG.1.const_mul (2 * Real.exp (-K p / 768))
  have hJnonneg (x : ℝ) : 0 ≤ J x := by dsimp only [J, G]; positivity
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ x in (-1 / 2 : ℝ)..0, J x :=
      intervalIntegral.integral_mono_on hab hint hJ.intervalIntegrable hpoint
    _ = ∫ x in Ioc (-1 / 2 : ℝ) 0, J x := intervalIntegral.integral_of_le hab
    _ ≤ ∫ x : ℝ, J x := setIntegral_le_integral hJ (Filter.Eventually.of_forall hJnonneg)
    _ = 2 * Real.exp (-K p / 768) * (∫ x : ℝ, G x) := integral_const_mul _ _
    _ ≤ 2 * Real.exp (-K p / 768) * (M * w p) :=
      mul_le_mul_of_nonneg_left hG.2 (by positivity)
    _ = (2 * M) * (w p * Real.exp (-K p / 768)) := by ring
    _ ≤ C * (w p * Real.exp (-K p / 768)) :=
      mul_le_mul_of_nonneg_right hMC (by positivity)
    _ = C * w p * Real.exp (-K p / 768) := by ring

/-- Polynomial absorption of the actual reflecting-endpoint entropy gap.
No relation between the barrier parameter and log N is used. -/
private theorem actual_entropy_remote_width_bound (p : Parameters) :
    2 * Real.exp (-((p.N : ℝ) / 300)) ≤
      1200 * w p * Real.exp (-K p / 768) := by
  let n : ℝ := p.N
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast p.N_pos
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast p.N_pos
  have hδ1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hδsq : p.delta ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ p.delta_pos.le hδ1 2
  have hKn : K p ≤ n := by
    have hh := mul_le_mul_of_nonneg_left hδsq hn.le
    simpa only [K, mul_one] using hh
  have hgap : n / 600 + K p / 768 ≤ n / 300 := by
    nlinarith only [hKn, hn]
  have hsplit : Real.exp (-(n / 300)) ≤
      Real.exp (-(n / 600)) * Real.exp (-K p / 768) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hgap]
  have hexp : n / 600 ≤ Real.exp (n / 600) := by
    have hh := Real.add_one_le_exp (n / 600)
    linarith only [hh]
  have hsmall : Real.exp (-(n / 600)) ≤ 600 / n := by
    calc
      _ = 1 / Real.exp (n / 600) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (n / 600) :=
        one_div_le_one_div_of_le (div_pos hn (by norm_num)) hexp
      _ = 600 / n := by field_simp [hn.ne'] <;> ring
  have hδn : p.delta ≤ n := hδ1.trans hn1
  have hprod : n * p.delta ≤ n ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hδn hn.le
    nlinarith only [hh]
  have hd : 0 < n * p.delta := mul_pos hn p.delta_pos
  have hroot : Real.sqrt (n * p.delta) ≤ n := by
    have hh := Real.sq_sqrt hd.le
    have hp := Real.sqrt_nonneg (n * p.delta)
    nlinarith only [hh, hp, hn, hprod]
  have hNw : 1 / n ≤ w p := by
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd) hroot
  have hsmallw : Real.exp (-(n / 600)) ≤ 600 * w p := by
    calc
      _ ≤ 600 / n := hsmall
      _ = 600 * (1 / n) := by ring
      _ ≤ 600 * w p := mul_le_mul_of_nonneg_left hNw (by norm_num)
  calc
    _ ≤ 2 * (Real.exp (-(n / 600)) * Real.exp (-K p / 768)) :=
      mul_le_mul_of_nonneg_left hsplit (by norm_num)
    _ ≤ 2 * ((600 * w p) * Real.exp (-K p / 768)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsmallw (Real.exp_pos _).le) (by norm_num)
    _ = _ := by ring

/-- Removal of one given genuine source cutoff from the actual centered entropy
well integral. The cutoff is an input object, so the same witness can be used
by the whole-state-grid quadrature theorem. -/
theorem actual_well_cutoff_removal
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hrange : ∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1)
    (hone : ∀ u : ℝ, |u| ≤ 1 / 8 → φ u = 1)
    (_hzero : ∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters,
      let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
      let A : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹
      let E : ℝ → ℝ := fun x => Real.exp (-((p.N : ℝ) * (FP x - FP (s p))))
      let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
      IntervalIntegrable (fun x => |A x * E x - A x * E x * χ x|)
        volume (-1) 0 ∧
      (∫ x in (-1 : ℝ)..0, |A x * E x - A x * E x * χ x|) ≤
        C * w p * Real.exp (-K p / 768) := by
  obtain ⟨Cn, hCn, hnear⟩ := actual_well_cutoff_near_integral_of_cutoff φ hφ hrange hone
  refine ⟨Cn + 1200, by positivity, ?_⟩
  intro p
  have hfar := actual_well_endpoint_cutoff_of_cutoff φ hφ hrange p
  have hnearP := hnear p
  refine ⟨hfar.1.trans hnearP.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hfar.1 hnearP.1]
  calc
    _ ≤ 2 * Real.exp (-((p.N : ℝ) / 300)) +
        Cn * w p * Real.exp (-K p / 768) := add_le_add hfar.2 hnearP.2
    _ ≤ 1200 * w p * Real.exp (-K p / 768) +
        Cn * w p * Real.exp (-K p / 768) :=
      add_le_add (actual_entropy_remote_width_bound p) le_rfl
    _ = (Cn + 1200) * w p * Real.exp (-K p / 768) := by ring

/-- Reuse the existing proved source regularity for one given genuine cutoff.
Append in ActualProfileDerivativeBounds's current Physical namespace. -/
theorem actual_well_profile_regularity_for_cutoff
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : ∀ u : ℝ, 1 / 4 ≤ |u| → φ u = 0)
    (p : Parameters) (hK : 1 ≤ K p) :
    let FP : ℝ → ℝ := CurieWeiss.entropyPotential (beta p)
    let χ : ℝ → ℝ := fun x => φ ((x + s p) / Real.sqrt p.delta)
    let gW : ℝ → ℝ := fun x => (Real.sqrt (1 - x ^ 2))⁻¹ *
      Real.exp (-((p.N : ℝ) * (FP x - FP (s p)))) * χ x
    ContDiff ℝ 2 gW ∧ HasCompactSupport gW ∧
      Function.support gW ⊆ Ioo (-1 : ℝ) 0 ∧
      Integrable (fun x : ℝ => |deriv (deriv gW) x|) := by
  exact actual_well_profile_regular_of_cutoff φ hφ hzero p hK

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
