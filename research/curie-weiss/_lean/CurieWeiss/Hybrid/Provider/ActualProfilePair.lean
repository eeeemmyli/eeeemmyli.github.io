module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual
public import CurieWeiss.Hybrid.Definitions.WellCoordinate
public import CurieWeiss.Hybrid.Definitions.WellReference
public import CurieWeiss.Hybrid.Definitions.SaddleReference
public import CurieWeiss.Hybrid.Definitions.WellDiffusion
public import CurieWeiss.Hybrid.Definitions.SaddleDiffusion
public import CurieWeiss.Hybrid.WellGeometry

import CurieWeiss.PhaseSymmetry
import CurieWeiss.Hybrid.Frozen.ResidualUniformBounds
import CurieWeiss.Hybrid.Frozen.AdjustedResidualIdentity

import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison
import CurieWeiss.Canonical.Pilot.PhaseLocalization
import CurieWeiss.Canonical.Pilot.ActualProfileDerivativeBounds
import CurieWeiss.Hybrid.Frozen.ResidualHasDerivAt

open MeasureTheory Set

namespace CurieWeiss.Hybrid.Provider.ActualProfilePair
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
private theorem reducedSlope_neg (β x : ℝ) :
    CurieWeiss.reducedSlope β (-x) = -CurieWeiss.reducedSlope β x := by
  unfold CurieWeiss.reducedSlope CurieWeiss.localTanh
  simp only [mul_neg, Real.tanh_neg]
  ring

private theorem primitive_even (β x : ℝ) :
    (∫ y in (0 : ℝ)..(-x), CurieWeiss.reducedSlope β y) =
      ∫ y in (0 : ℝ)..x, CurieWeiss.reducedSlope β y := by
  let f : ℝ → ℝ := CurieWeiss.reducedSlope β
  have hc : (∫ y in (0 : ℝ)..x, f (-y)) = ∫ y in (-x)..(0 : ℝ), f y := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := x))
  have ho : (∫ y in (0 : ℝ)..x, f (-y)) = -(∫ y in (0 : ℝ)..x, f y) := by
    calc
      _ = ∫ y in (0 : ℝ)..x, -f y := by
        apply congrArg (fun G : ℝ → ℝ => ∫ y in (0 : ℝ)..x, G y)
        funext y
        exact reducedSlope_neg β y
      _ = _ := intervalIntegral.integral_neg
  change (∫ y in (0 : ℝ)..(-x), f y) = ∫ y in (0 : ℝ)..x, f y
  rw [intervalIntegral.integral_symm (-x) 0, ← hc, ho, neg_neg]

private def reflected (x : CurieWeiss.Physical.Coordinate) :
    CurieWeiss.Physical.Coordinate :=
  ⟨-x.val, by constructor <;> linarith only [x.property.1, x.property.2]⟩

private theorem limitingPotential_reflected (p : CurieWeiss.Physical.Parameters)
    (x : CurieWeiss.Physical.Coordinate) :
    CurieWeiss.Hybrid.limitingPotential p (reflected x) =
      CurieWeiss.Hybrid.limitingPotential p x := by
  exact primitive_even (CurieWeiss.Physical.beta p) x.val

private theorem finiteResidual_reflected (p : CurieWeiss.Physical.Parameters)
    (x : CurieWeiss.Physical.Coordinate) :
    CurieWeiss.Hybrid.finiteResidual p (reflected x) =
      CurieWeiss.Hybrid.finiteResidual p x := by
  unfold CurieWeiss.Hybrid.finiteResidual
  rw [limitingPotential_reflected]
  simp only [CurieWeiss.Physical.V, CurieWeiss.Physical.H, reflected,
    CurieWeiss.exactPotential_even, mul_neg, Real.cosh_neg]

-- This is the hcosh subidentity inside the admitted low-level legacy theorem
-- Physical.exact_amplitude_cosh_identity; its proof is extracted directly,
-- generalized from beta p to arbitrary beta. No legacy module is imported.
private theorem hyperbolic_amplitude_base (β x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1-x*CurieWeiss.localTanh β x)*Real.cosh (β*x) =
      Real.sqrt (1-x^2)*Real.cosh (CurieWeiss.thermodynamicSlope β x) := by
  have hrad : 0 < 1-x^2 := by
    have hp : 0 < 1+x := by linarith only [hx.1]
    have hm : 0 < 1-x := by linarith only [hx.2]
    nlinarith only [mul_pos hp hm]
  have hb : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr hrad
  have hH : 0 < Real.cosh (β*x) := Real.cosh_pos _
  symm
  unfold CurieWeiss.thermodynamicSlope CurieWeiss.localTanh
  rw [Real.cosh_sub, Real.cosh_artanh hx, Real.sinh_artanh hx,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hb.ne', hH.ne']

private theorem hyperbolic_amplitude_sinh (β x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (x-CurieWeiss.localTanh β x)*Real.cosh (β*x) =
      Real.sqrt (1-x^2)*Real.sinh (CurieWeiss.thermodynamicSlope β x) := by
  have hrad : 0 < 1-x^2 := by
    have hp : 0 < 1+x := by linarith only [hx.1]
    have hm : 0 < 1-x := by linarith only [hx.2]
    nlinarith only [mul_pos hp hm]
  have hb : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr hrad
  have hH : 0 < Real.cosh (β*x) := Real.cosh_pos _
  symm
  unfold CurieWeiss.thermodynamicSlope CurieWeiss.localTanh
  rw [Real.sinh_sub, Real.sinh_artanh hx, Real.cosh_artanh hx,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hb.ne', hH.ne']

private theorem central_three_derivative_bounds (p : CurieWeiss.Physical.Parameters) (y : ℝ)
    (hy : |y| ≤ 3 * Real.sqrt p.delta) :
    y ∈ Ioo (-1 : ℝ) 1 ∧
      |1 / (1 - y ^ 2) - CurieWeiss.Physical.beta p| ≤ 12 * p.delta := by
  have hsq := Real.sq_sqrt p.delta_pos.le
  have hy2 : y ^ 2 ≤ 9 * p.delta := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hh
    nlinarith only [hh, hsq]
  have hden : 0 < 1 - y ^ 2 := by nlinarith only [hy2, p.delta_le]
  have hmem : y ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith only [hy2, p.delta_le, sq_nonneg y]
  refine ⟨hmem, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh : 1 ≤ 1 / (1 - y ^ 2) :=
      (le_div_iff₀ hden).2 (by nlinarith only [sq_nonneg y])
    dsimp only [CurieWeiss.Physical.beta]
    linarith only [hh, p.delta_pos]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hden).2
    dsimp only [CurieWeiss.Physical.beta]
    have hsmall : 0 ≤ p.delta * (4 - 117 * p.delta) :=
      mul_nonneg p.delta_pos.le (by linarith only [p.delta_le])
    nlinarith only [hy2, p.delta_pos, hsmall,
      mul_le_mul_of_nonneg_left hy2 (mul_nonneg (by norm_num) p.delta_pos.le : 0 ≤ 13 * p.delta)]

private theorem central_three_lipschitz (p : CurieWeiss.Physical.Parameters) (a b : ℝ)
    (ha : |a| ≤ 3 * Real.sqrt p.delta) (hb : |b| ≤ 3 * Real.sqrt p.delta) :
    |CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) b -
      CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) a| ≤
        (12 * p.delta) * |b - a| := by
  let S := Icc (-(3 * Real.sqrt p.delta)) (3 * Real.sqrt p.delta)
  have hd (y : ℝ) (hy : y ∈ S) := central_three_derivative_bounds p y (abs_le.mpr hy)
  have hder (y : ℝ) (hy : y ∈ S) :
      HasDerivWithinAt (CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p))
        (1 / (1 - y ^ 2) - CurieWeiss.Physical.beta p) S y := by
    convert ((CurieWeiss.hasDerivAt_artanh_exact y (hd y hy).1).sub
      ((hasDerivAt_id y).const_mul (CurieWeiss.Physical.beta p))).hasDerivWithinAt using 1
    · rfl
    · simp only [mul_one]
  have hbound (y : ℝ) (hy : y ∈ S) :
      ‖1 / (1 - y ^ 2) - CurieWeiss.Physical.beta p‖ ≤ 12 * p.delta := by
    simpa only [Real.norm_eq_abs] using (hd y hy).2
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc _ _) (abs_le.mp ha) (abs_le.mp hb)

private theorem tanh_ge_half (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.tanh u := by
  have hc := CurieWeiss.sub_tanh_le_cubic u hu
  have hu2 : u^2 ≤ 1 := by nlinarith only [hu,hu1]
  have hu3 := mul_le_mul_of_nonneg_left hu2 hu
  nlinarith only [hc,hu3,hu]

private theorem tanh_le_half (u : ℝ) (hu : u ≤ 0) (hu1 : -1 ≤ u) :
    Real.tanh u ≤ u / 2 := by
  have h := tanh_ge_half (-u) (by linarith only [hu]) (by linarith only [hu1])
  rw [Real.tanh_neg] at h
  linarith only [h]

private theorem slope_abs_le_one (p : CurieWeiss.Physical.Parameters)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    |CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x| ≤ 1 := by
  have hx1 : x < 1 := hx.2.trans_lt (by norm_num)
  have hx2 : x^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ hx.1 hx.2 2
    norm_num at h
    exact h
  have hd : 0 < 1-x^2 := by linarith only [hx2]
  have hcross := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) hd)).1
    (CurieWeiss.artanh_cubic_upper x hx.1 hx1)
  have hpow := mul_le_mul_of_nonneg_right hx2 hx.1
  have hratio : Real.artanh x-x ≤ x := by
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<3) hd)).1
    have hm := mul_nonneg hx.1 (sub_nonneg.mpr hx2)
    nlinarith only [hcross,hpow,hm,hx.1]
  have hβ0 : 0 ≤ CurieWeiss.Physical.beta p := by
    unfold CurieWeiss.Physical.beta; linarith only [p.delta_pos]
  have hβ2 : CurieWeiss.Physical.beta p ≤ 2 := by
    unfold CurieWeiss.Physical.beta; linarith only [p.delta_le]
  have hβx0 := mul_nonneg hβ0 hx.1
  have hβx1 : CurieWeiss.Physical.beta p*x ≤ 1 := by
    have h := mul_le_mul hβ2 hx.2 hx.1 (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  have hlow := CurieWeiss.artanh_cubic_lower x hx.1 hx1
  have hx3 : 0 ≤ x^3 := pow_nonneg hx.1 _
  apply abs_le.mpr
  unfold CurieWeiss.thermodynamicSlope
  constructor <;> linarith only [hratio,hβx0,hβx1,hlow,hx3,hx.1,hx.2]

private theorem slope_nonneg_above_s (p : CurieWeiss.Physical.Parameters)
    (x : ℝ) (hxs : CurieWeiss.Physical.s p ≤ x) (hx1 : x < 1) :
    0 ≤ CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hroot : Real.artanh (CurieWeiss.Physical.s p) =
      (1 + p.delta) * CurieWeiss.Physical.s p :=
    (CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hxp : 0 < x := hs.1.trans_le hxs
  have h := CurieWeiss.artanh_ratio_strictMono.monotoneOn hs ⟨hxp,hx1⟩ hxs
  change Real.artanh (CurieWeiss.Physical.s p)/CurieWeiss.Physical.s p ≤ Real.artanh x/x at h
  rw [hroot,mul_div_cancel_right₀ _ hs.1.ne'] at h
  have hm := (le_div_iff₀ hxp).mp h
  unfold CurieWeiss.thermodynamicSlope CurieWeiss.Physical.beta
  linarith only [hm]

private theorem reducedSlope_half_below_s (p : CurieWeiss.Physical.Parameters)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (CurieWeiss.Physical.s p)) :
    CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ≤
      CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x/2 := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsHalf : CurieWeiss.Physical.s p ≤ 1/2 :=
    (CurieWeiss.Physical.s_lt_quarter p).le.trans (by norm_num)
  have ha := abs_le.mp (slope_abs_le_one p x ⟨hx.1,hx.2.trans hsHalf⟩)
  have hn : CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x ≤ 0 := by
    by_cases hx0 : x = 0
    · simp [hx0, CurieWeiss.thermodynamicSlope]
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hroot : Real.artanh (CurieWeiss.Physical.s p) =
          (1 + p.delta) * CurieWeiss.Physical.s p :=
        (CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le).1.2
      have h := CurieWeiss.artanh_ratio_strictMono.monotoneOn
        ⟨hxp, hx.2.trans_lt hs.2⟩ hs hx.2
      change Real.artanh x / x ≤ Real.artanh (CurieWeiss.Physical.s p) / CurieWeiss.Physical.s p at h
      rw [hroot, mul_div_cancel_right₀ _ hs.1.ne'] at h
      have hm := (div_le_iff₀ hxp).mp h
      dsimp only [CurieWeiss.thermodynamicSlope, CurieWeiss.Physical.beta]
      linarith only [hm]
  rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) x
    ⟨by linarith only [hx.1],hx.2.trans_lt hs.2⟩]
  exact tanh_le_half _ hn ha.1

private theorem reducedSlope_half_above_s (p : CurieWeiss.Physical.Parameters)
    (x : ℝ) (hx : x ∈ Icc (CurieWeiss.Physical.s p) (1/2)) :
    CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x/2 ≤
      CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hxp : 0 < x := hs.1.trans_le hx.1
  have ha := abs_le.mp (slope_abs_le_one p x ⟨hxp.le,hx.2⟩)
  have hn := slope_nonneg_above_s p x hx.1 (hx.2.trans_lt (by norm_num))
  rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) x
    ⟨by linarith only [hxp],hx.2.trans_lt (by norm_num)⟩]
  exact tanh_ge_half _ hn ha.2

private def L (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..x, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r

private def W (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  L p x - CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x/2

private theorem W_continuousOn (p : CurieWeiss.Physical.Parameters) :
    ContinuousOn (W p) (Icc (0 : ℝ) (1/2)) := by
  have hL : ContinuousOn (L p) (Icc (0 : ℝ) (1/2)) :=
    (CurieWeiss.Hybrid.continuousOn_limitingPotential_raw (CurieWeiss.Physical.beta p)).mono
      (fun y hy => ⟨by linarith only [hy.1],by linarith only [hy.2]⟩)
  exact hL.sub ((CurieWeiss.continuous_entropyPotential (CurieWeiss.Physical.beta p)).continuousOn.div_const 2)

private theorem W_hasDerivAt (p : CurieWeiss.Physical.Parameters)
    (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (W p)
      (CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x -
        CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x/2) x := by
  exact (CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope
    (CurieWeiss.Physical.beta p) x hx).sub
      ((CurieWeiss.hasDerivAt_entropyPotential (CurieWeiss.Physical.beta p) x hx).div_const 2)

private theorem W_antitone (p : CurieWeiss.Physical.Parameters) :
    AntitoneOn (W p) (Icc (0 : ℝ) (CurieWeiss.Physical.s p)) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsHalf : CurieWeiss.Physical.s p ≤ 1/2 :=
    (CurieWeiss.Physical.s_lt_quarter p).le.trans (by norm_num)
  have hsub : Icc (0 : ℝ) (CurieWeiss.Physical.s p) ⊆ Icc (0 : ℝ) (1/2) :=
    fun y hy => ⟨hy.1,hy.2.trans hsHalf⟩
  apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (CurieWeiss.Physical.s p))
    ((W_continuousOn p).mono hsub)
  · intro y hy
    have hy' := interior_subset hy
    exact (W_hasDerivAt p y
      ⟨by linarith only [hy'.1],hy'.2.trans_lt hs.2⟩).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' := interior_subset hy
    rw [(W_hasDerivAt p y
      ⟨by linarith only [hy'.1],hy'.2.trans_lt hs.2⟩).deriv]
    exact sub_nonpos.mpr (reducedSlope_half_below_s p y hy')

private theorem W_monotone (p : CurieWeiss.Physical.Parameters) :
    MonotoneOn (W p) (Icc (CurieWeiss.Physical.s p) (1/2)) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsub : Icc (CurieWeiss.Physical.s p) (1/2) ⊆ Icc (0 : ℝ) (1/2) :=
    fun y hy => ⟨hs.1.le.trans hy.1,hy.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc (CurieWeiss.Physical.s p) (1/2))
    ((W_continuousOn p).mono hsub)
  · intro y hy
    have hy' := interior_subset hy
    exact (W_hasDerivAt p y
      ⟨by linarith only [hy'.1,hs.1],hy'.2.trans_lt (by norm_num)⟩).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' := interior_subset hy
    rw [(W_hasDerivAt p y
      ⟨by linarith only [hy'.1,hs.1],hy'.2.trans_lt (by norm_num)⟩).deriv]
    exact sub_nonneg.mpr (reducedSlope_half_above_s p y hy')

private theorem limiting_gap_entropy_transfer (p : CurieWeiss.Physical.Parameters)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1/2)) :
    (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y -
        CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p))/2 ≤
      L p y-L p (CurieWeiss.Physical.s p) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsHalf : CurieWeiss.Physical.s p ≤ 1/2 :=
    (CurieWeiss.Physical.s_lt_quarter p).le.trans (by norm_num)
  have hmin : W p (CurieWeiss.Physical.s p) ≤ W p y := by
    by_cases hys : y ≤ CurieWeiss.Physical.s p
    · exact W_antitone p ⟨hy.1,hys⟩ ⟨hs.1.le,le_rfl⟩ hys
    · have hsy := le_of_not_ge hys
      exact W_monotone p ⟨le_rfl,hsHalf⟩ ⟨hsy,hy.2⟩ hsy
  dsimp only [W] at hmin
  linarith only [hmin]

private theorem limiting_saddle_entropy_transfer (p : CurieWeiss.Physical.Parameters)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (CurieWeiss.Physical.s p)) :
    L p y ≤ CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y/2 := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have h := W_antitone p ⟨le_rfl,hs.1.le⟩ hy hy.1
  have h0 : W p 0 = 0 := by simp [W,L,CurieWeiss.entropyPotential_zero]
  rw [h0] at h
  dsimp only [W] at h
  linarith only [h]

private theorem limiting_gap_positive (p : CurieWeiss.Physical.Parameters)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1/2)) :
    (p.delta/12)*(y-CurieWeiss.Physical.s p)^2 ≤ L p y-L p (CurieWeiss.Physical.s p) := by
  have hF := CurieWeiss.entropy_phase_gaussian_positive p.delta (CurieWeiss.Physical.s p) y
    p.delta_pos p.delta_le (CurieWeiss.Physical.s_mem_Ioo p)
    (CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le).1.2
    ⟨hy.1,hy.2.trans (by norm_num)⟩
  have hL := limiting_gap_entropy_transfer p y hy
  change (p.delta/6)*(y-CurieWeiss.Physical.s p)^2 ≤
    CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y-
      CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) at hF
  linarith only [hF,hL]

private theorem limiting_saddle_below_s (p : CurieWeiss.Physical.Parameters)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (CurieWeiss.Physical.s p)) :
    L p y ≤ -(p.delta/12)*y^2 := by
  have hF := CurieWeiss.Physical.entropy_saddle_bound p y
    (by simpa only [abs_of_nonneg hy.1] using hy.2)
  have hL := limiting_saddle_entropy_transfer p y hy
  change CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y ≤ -(p.delta/6)*y^2 at hF
  linarith only [hF,hL]

private theorem well_window_negative (p : CurieWeiss.Physical.Parameters) (x : ℝ)
    (hx : |x+CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta/3) : x < 0 := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hs2 := CurieWeiss.root_sq_ge_two_delta p.delta (CurieWeiss.Physical.s p)
    p.delta_pos p.delta_le hs
    (CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hsqr : Real.sqrt p.delta ≤ CurieWeiss.Physical.s p := by
    nlinarith only [hr,hr2,hs2,hs.1]
  have hxx := (abs_le.mp hx).2
  linarith only [hxx,hsqr,hs.1]


private theorem centered_limiting_phase_quartic (p : CurieWeiss.Physical.Parameters)
    (a b : ℝ) (ha : |a| ≤ 3 * Real.sqrt p.delta)
    (hb : |b| ≤ 3 * Real.sqrt p.delta)
    (hzero : CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) a = 0) :
    |(L p b - CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) b) -
      (L p a - CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) a)| ≤
      576 * p.delta ^ 3 * |b - a| ^ 4 := by
  let S := uIcc a b
  let G : ℝ → ℝ := fun y => L p y - CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y
  let D : ℝ → ℝ := fun y => CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y -
    CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) y
  have hseg (y : ℝ) (hy : y ∈ S) :=
    CurieWeiss.Physical.centered_segment_bounds a b y (3 * Real.sqrt p.delta) ha hb hy
  have hder (y : ℝ) (hy : y ∈ S) : HasDerivWithinAt G (D y) S y := by
    have hm := (central_three_derivative_bounds p y (hseg y hy).1).1
    exact ((CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope
      (CurieWeiss.Physical.beta p) y hm).sub
      (CurieWeiss.hasDerivAt_entropyPotential (CurieWeiss.Physical.beta p) y hm)).hasDerivWithinAt
  have hbound (y : ℝ) (hy : y ∈ S) :
      ‖D y‖ ≤ ((12 * p.delta) * |b - a|) ^ 3 / 3 := by
    have hm := (central_three_derivative_bounds p y (hseg y hy).1).1
    have hf := central_three_lipschitz p a y ha (hseg y hy).1
    rw [hzero, sub_zero] at hf
    have hf' := hf.trans (mul_le_mul_of_nonneg_left (hseg y hy).2
      (mul_nonneg (by norm_num) p.delta_pos.le))
    have hcube := pow_le_pow_left₀ (abs_nonneg _) hf' 3
    have ht := (CurieWeiss.Physical.centered_tanh_abs_bounds
      (CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) y)).2
    change |D y| ≤ _
    dsimp only [D]
    rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) y hm]
    exact ht.trans (div_le_div_of_nonneg_right hcube (by norm_num))
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc _ _) (left_mem_uIcc : a ∈ S) (right_mem_uIcc : b ∈ S)
  calc
    _ ≤ (((12 * p.delta) * |b - a|) ^ 3 / 3) * |b - a| := by
      simpa only [Real.norm_eq_abs] using hM
    _ = 576 * p.delta ^ 3 * |b - a| ^ 4 := by ring

-- Reused lower-level algebra/calculus proof text from admitted ResidualUniformBounds.
private theorem quotient_gap_bound (n β q t z : ℝ)
    (hn : 1 ≤ n) (hβ : |β| ≤ 2) (hq0 : 0 ≤ q)
    (hqsmall : q ≤ 1 / 1000) (hq : q ≤ 2 / n)
    (herr : |n * q - β| ≤ 1 / n) (ht : |t| ≤ 1) (hz : |z| ≤ 1) :
    |n * q / (1 + q * t * z) - β| ≤ 10 / n := by
  have hn0 : 0 < n := by linarith only [hn]
  have htz : |t * z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ht hz (abs_nonneg z) (by norm_num)).trans (by norm_num)
  have hqz : |q * t * z| ≤ q := by
    rw [mul_assoc, abs_mul, abs_of_nonneg hq0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htz hq0
  have hd : (1 / 2 : ℝ) ≤ 1 + q * t * z := by
    have h := (abs_le.mp hqz).1
    linarith only [h, hqsmall]
  have hd0 : 0 < 1 + q * t * z := lt_of_lt_of_le (by norm_num) hd
  have hnum : |(n * q - β) - β * (q * t * z)| ≤ 5 / n := by
    calc
      _ ≤ |n * q - β| + |β * (q * t * z)| := abs_sub _ _
      _ = |n * q - β| + |β| * |q * t * z| := by rw [abs_mul]
      _ ≤ 1 / n + 2 * q := add_le_add herr (mul_le_mul hβ hqz (abs_nonneg _) (by norm_num))
      _ ≤ 1 / n + 2 * (2 / n) := by gcongr
      _ = 5 / n := by ring
  have heq : n * q / (1 + q * t * z) - β =
      ((n * q - β) - β * (q * t * z)) / (1 + q * t * z) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hd0]
  apply (div_le_iff₀ hd0).2
  calc
    _ ≤ 5 / n := hnum
    _ = (10 / n) * (1 / 2) := by ring
    _ ≤ (10 / n) * (1 + q * t * z) :=
      mul_le_mul_of_nonneg_left hd (div_nonneg (by norm_num) hn0.le)

private theorem residual_factor_bound (t z u : ℝ)
    (ht : |t| ≤ 1) (hz : |z| ≤ 1) :
    |t * (1 - z ^ 2) * u| ≤ |u| := by
  have hz2 : z ^ 2 ≤ 1 := by nlinarith only [(abs_le.mp hz).1, (abs_le.mp hz).2]
  have hfactor : |1 - z ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz2)]
    linarith only [sq_nonneg z]
  rw [abs_mul, abs_mul]
  have h := mul_le_mul ht hfactor (abs_nonneg _) (by norm_num)
  nlinarith only [h, abs_nonneg u]

private def den (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  1 + CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) *
    CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
    CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x

private def remainder (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
    (1 - CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2) *
    ((p.N : ℝ) * CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) / den p x -
      CurieWeiss.Physical.beta p)

private theorem quotient_bound (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(p.N : ℝ) * CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) / den p x -
      CurieWeiss.Physical.beta p| ≤ 10 / (p.N : ℝ) := by
  let n : ℝ := p.N
  let b := CurieWeiss.Physical.beta p
  let q := CurieWeiss.finiteQ p.N b
  let t := CurieWeiss.localTanh b x
  let z := CurieWeiss.reducedSlope b x
  have hn : 0 < n := Nat.cast_pos.mpr p.N_pos
  have hn1 : 1 ≤ n := by
    change (1 : ℝ) ≤ (p.N : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt p.N_pos)
  have hb0 : 0 ≤ b := by dsimp [b, CurieWeiss.Physical.beta]; linarith only [p.delta_pos]
  have hb2 : b ≤ 2 := by dsimp [b, CurieWeiss.Physical.beta]; linarith only [p.delta_le]
  have hqb := CurieWeiss.Physical.centered_q_bounds p hK
  have hq0 : 0 ≤ q := hqb.1
  have hqsmall : q ≤ 1 / 1000 := hqb.2.1
  have hqerr : |q-b/n| ≤ 1/n^3 := hqb.2.2
  have hqmesh : q ≤ 2/n :=
    (CurieWeiss.tanh_le_self _ (div_nonneg hb0 hn.le)).trans
      (div_le_div_of_nonneg_right hb2 hn.le)
  have hNq2 : |n*q-b| ≤ 1/n^2 := by
    calc
      _ = |n*(q-b/n)| := by congr 1; field_simp [hn.ne']
      _ = n*|q-b/n| := by rw [abs_mul, abs_of_pos hn]
      _ ≤ n*(1/n^3) := mul_le_mul_of_nonneg_left hqerr hn.le
      _ = 1/n^2 := by field_simp [hn.ne']
  have hNq : |n*q-b| ≤ 1/n := hNq2.trans
    (one_div_le_one_div_of_le hn (by nlinarith only [hn1] : n ≤ n^2))
  have ht : |t| ≤ 1 := by
    simpa only [t, CurieWeiss.localTanh] using (Real.abs_tanh_lt_one (b*x)).le
  have hz : |z| ≤ 1 := CurieWeiss.Hybrid.reducedSlope_abs_le_one b x hx
  exact quotient_gap_bound n b q t z hn1
    (by rw [abs_of_nonneg hb0]; exact hb2) hq0 hqsmall hqmesh hNq ht hz

private theorem remainder_bound (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |remainder p x| ≤ 10/(p.N : ℝ) := by
  have ht : |CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x| ≤ 1 := by
    simpa only [CurieWeiss.localTanh] using
      (Real.abs_tanh_lt_one (CurieWeiss.Physical.beta p*x)).le
  have hz := CurieWeiss.Hybrid.reducedSlope_abs_le_one (CurieWeiss.Physical.beta p) x hx
  exact (residual_factor_bound _ _ _ ht hz).trans (quotient_bound p hK x hx)

private theorem remainder_continuousOn (p : CurieWeiss.Physical.Parameters) :
    ContinuousOn (remainder p) (Icc (-1 : ℝ) 1) := by
  have ht := (CurieWeiss.continuous_localTanh (CurieWeiss.Physical.beta p)).continuousOn
    (s := Icc (-1 : ℝ) 1)
  have hz := CurieWeiss.continuousOn_reducedSlope (CurieWeiss.Physical.beta p)
  have hd : ContinuousOn (den p) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.add ((continuousOn_const.mul ht).mul hz)
  have hq : ContinuousOn (fun x => (p.N : ℝ)*
      CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p)/den p x)
      (Icc (-1 : ℝ) 1) := by
    apply continuousOn_const.div hd
    intro x hx
    exact (CurieWeiss.reduced_denominator_pos p.N (CurieWeiss.Physical.beta p)
      x p.N_pos hx.1 hx.2).ne'
  exact (ht.mul (continuousOn_const.sub (hz.pow 2))).mul (hq.sub continuousOn_const)

private def residualRaw (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  (p.N : ℝ) * (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x -
    ∫ r in (0 : ℝ)..x, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r) -
    Real.log (Real.cosh (CurieWeiss.Physical.beta p*x))

private def derivativeRaw (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  -CurieWeiss.Physical.beta p * CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
    CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2 + remainder p x

private theorem centered_residual_variation (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (a b : ℝ)
    (ha : |a| ≤ 3 * Real.sqrt p.delta) (hb : |b| ≤ 3 * Real.sqrt p.delta)
    (hzero : CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) a = 0) :
    |residualRaw p b - residualRaw p a| ≤
      288 * p.delta ^ 2 * |b - a| ^ 3 + (10 / (p.N : ℝ)) * |b - a| := by
  let S := uIcc a b
  have hseg (y : ℝ) (hy : y ∈ S) :=
    CurieWeiss.Physical.centered_segment_bounds a b y (3 * Real.sqrt p.delta) ha hb hy
  have hder (y : ℝ) (hy : y ∈ S) :
      HasDerivWithinAt (residualRaw p) (derivativeRaw p y) S y :=
    (CurieWeiss.Hybrid.residual_hasDerivAt p y
      (central_three_derivative_bounds p y (hseg y hy).1).1).hasDerivWithinAt
  have hbta : |CurieWeiss.Physical.beta p| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [CurieWeiss.Physical.beta]; linarith only [p.delta_pos])]
    dsimp only [CurieWeiss.Physical.beta]
    linarith only [p.delta_le]
  have hbound (y : ℝ) (hy : y ∈ S) :
      ‖derivativeRaw p y‖ ≤ 288 * p.delta ^ 2 * |b - a| ^ 2 + 10 / (p.N : ℝ) := by
    have hm := (central_three_derivative_bounds p y (hseg y hy).1).1
    have hf := central_three_lipschitz p a y ha (hseg y hy).1
    rw [hzero, sub_zero] at hf
    have hf' := hf.trans (mul_le_mul_of_nonneg_left (hseg y hy).2
      (mul_nonneg (by norm_num) p.delta_pos.le))
    have hz : |CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y| ≤
        (12 * p.delta) * |b - a| := by
      rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) y hm]
      exact (CurieWeiss.Physical.centered_tanh_abs_bounds _).1.trans hf'
    have hz2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
    have ht : |CurieWeiss.localTanh (CurieWeiss.Physical.beta p) y| ≤ 1 :=
      (Real.abs_tanh_lt_one _).le
    have hlead : |-(CurieWeiss.Physical.beta p) *
        CurieWeiss.localTanh (CurieWeiss.Physical.beta p) y *
        CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y ^ 2| ≤
        288 * p.delta ^ 2 * |b - a| ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_pow]
      have hh := mul_le_mul hbta ht (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      have hh' := mul_le_mul hh hz2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 1)
      convert hh' using 1 <;> ring
    have hr := remainder_bound p hK y ⟨hm.1.le, hm.2.le⟩
    change |derivativeRaw p y| ≤ _
    exact (abs_add_le _ _).trans (add_le_add hlead hr)
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc _ _) (left_mem_uIcc : a ∈ S) (right_mem_uIcc : b ∈ S)
  calc
    _ ≤ (288 * p.delta ^ 2 * |b - a| ^ 2 + 10 / (p.N : ℝ)) * |b - a| := by
      simpa only [Real.norm_eq_abs] using hM
    _ = 288 * p.delta ^ 2 * |b - a| ^ 3 + (10 / (p.N : ℝ)) * |b - a| := by ring


                                                                                    
-- Uses existing ActualProfilePair private names; no builds or production edits.

private theorem limiting_monotone_above_s (p : CurieWeiss.Physical.Parameters) :
    MonotoneOn (L p) (Icc (CurieWeiss.Physical.s p) 1) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hcont : ContinuousOn (L p) (Icc (CurieWeiss.Physical.s p) 1) :=
    (CurieWeiss.Hybrid.continuousOn_limitingPotential_raw (CurieWeiss.Physical.beta p)).mono
      (fun y hy => ⟨by linarith only [hy.1,hs.1],hy.2⟩)
  apply monotoneOn_of_deriv_nonneg (convex_Icc (CurieWeiss.Physical.s p) 1) hcont
  · intro y hy
    simp only [interior_Icc] at hy
    exact (CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope
      (CurieWeiss.Physical.beta p) y
      ⟨by linarith only [hy.1,hs.1],hy.2⟩).differentiableAt.differentiableWithinAt
  · intro y hy
    simp only [interior_Icc] at hy
    have hym : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [hy.1,hs.1],hy.2⟩
    change 0 ≤ deriv (fun z : ℝ => ∫ r in (0 : ℝ)..z,
      CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r) y
    rw [(CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope
      (CurieWeiss.Physical.beta p) y hym).deriv]
    rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) y hym]
    exact CurieWeiss.tanh_nonneg_of_nonneg _ (slope_nonneg_above_s p y hy.1.le hy.2)

private theorem limiting_gap_global_positive (p : CurieWeiss.Physical.Parameters)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    (p.delta/192)*(y-CurieWeiss.Physical.s p)^2 ≤ L p y-L p (CurieWeiss.Physical.s p) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsq := CurieWeiss.Physical.s_lt_quarter p
  by_cases hyhalf : y ≤ 1/2
  · have hnear := limiting_gap_positive p y ⟨hy.1,hyhalf⟩
    have hnon := mul_nonneg p.delta_pos.le (sq_nonneg (y-CurieWeiss.Physical.s p))
    nlinarith only [hnear,hnon]
  · have hhalf : (1/2 : ℝ) ≤ y := le_of_not_ge hyhalf
    have hmid := limiting_gap_positive p (1/2) ⟨by norm_num,le_rfl⟩
    have hquad : (1/16 : ℝ) ≤ (1/2-CurieWeiss.Physical.s p)^2 := by
      have hh : (1/4 : ℝ) ≤ 1/2-CurieWeiss.Physical.s p := by linarith only [hsq]
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hh 2
      norm_num at hp
      exact hp
    have hmul := mul_le_mul_of_nonneg_left hquad
      (div_nonneg p.delta_pos.le (by norm_num : (0:ℝ)≤12))
    have hfixed : p.delta/192 ≤ L p (1/2)-L p (CurieWeiss.Physical.s p) := by
      nlinarith only [hmid,hmul]
    have hmono := limiting_monotone_above_s p
      ⟨by linarith only [hsq],by norm_num⟩
      ⟨by linarith only [hsq,hhalf],hy.2⟩ hhalf
    have hdist : (y-CurieWeiss.Physical.s p)^2 ≤ 1 := by
      have hd0 : 0 ≤ y-CurieWeiss.Physical.s p := by linarith only [hhalf,hsq]
      have hd1 : y-CurieWeiss.Physical.s p ≤ 1 := by linarith only [hy.2,hs.1]
      nlinarith only [hd0,hd1]
    have hdistmul := mul_le_mul_of_nonneg_left hdist
      (div_nonneg p.delta_pos.le (by norm_num : (0:ℝ)≤192))
    nlinarith only [hfixed,hmono,hdistmul]

private theorem limiting_rounded_saddle_positive (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (y : ℝ)
    (hy0 : 0 ≤ y) (hyround : y ≤ CurieWeiss.Physical.s p+1/(p.N:ℝ)) :
    L p y ≤ -(p.delta/48)*y^2 := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  by_cases hys : y ≤ CurieWeiss.Physical.s p
  · have hsmall := limiting_saddle_below_s p y ⟨hy0,hys⟩
    have hnon := mul_nonneg p.delta_pos.le (sq_nonneg y)
    nlinarith only [hsmall,hnon]
  · have hsy : CurieWeiss.Physical.s p ≤ y := le_of_not_ge hys
    have hn : 0 < (p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
    have hinv0 : 0 ≤ 1/(p.N:ℝ) := (one_div_pos.mpr hn).le
    have hmesh : 1/(p.N:ℝ) ≤ p.delta^2 :=
      (div_le_iff₀ hn).2 (by simpa only [CurieWeiss.Physical.K,mul_comm] using hK)
    have hs2 := CurieWeiss.root_sq_ge_two_delta p.delta (CurieWeiss.Physical.s p)
      p.delta_pos p.delta_le hs
      (CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le).1.2
    have hss : CurieWeiss.Physical.s p^2 ≤ CurieWeiss.Physical.s p := by
      nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
    have hd2 := mul_le_mul_of_nonneg_left p.delta_le p.delta_pos.le
    have hinvs : 1/(p.N:ℝ) ≤ CurieWeiss.Physical.s p/12 := by
      nlinarith only [hmesh,hd2,hs2,hss,hs.1]
    have hinvsq : (1/(p.N:ℝ))^2 ≤ CurieWeiss.Physical.s p^2/144 := by
      have hp := pow_le_pow_left₀ hinv0 hinvs 2
      nlinarith only [hp]
    have hy2 : y^2 ≤ 2*CurieWeiss.Physical.s p^2 := by
      have hybound : y ≤ (13/12:ℝ)*CurieWeiss.Physical.s p := by
        linarith only [hyround,hinvs]
      have hp := pow_le_pow_left₀ hy0 hybound 2
      nlinarith only [hp,sq_nonneg (CurieWeiss.Physical.s p)]
    have hr := Real.sqrt_nonneg p.delta
    have hr2 := Real.sq_sqrt p.delta_pos.le
    have hsup := (CurieWeiss.Physical.s_bounds p).2
    have hscentral : CurieWeiss.Physical.s p ≤ (7/4:ℝ)*Real.sqrt p.delta := by
      nlinarith only [hr,hr2,hs.1,hsup]
    have hδr : p.delta ≤ Real.sqrt p.delta := by
      nlinarith only [hr,hr2,p.delta_pos,p.delta_le]
    have hmeshcentral : 1/(p.N:ℝ) ≤ Real.sqrt p.delta/4 := by
      nlinarith only [hmesh,hδr,hd2,p.delta_pos,p.delta_le]
    have hycentral : y ≤ 2*Real.sqrt p.delta := by
      linarith only [hyround,hscentral,hmeshcentral]
    have hyphysical : y < 1 := by
      have hyr2 := pow_le_pow_left₀ hy0 hycentral 2
      nlinarith only [hyr2,hr2,p.delta_le,hy0]
    have hroot : Real.artanh (CurieWeiss.Physical.s p) =
        (1+p.delta)*CurieWeiss.Physical.s p :=
      (CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le).1.2
    have hfzero : CurieWeiss.thermodynamicSlope (1+p.delta) (CurieWeiss.Physical.s p) = 0 := by
      simp only [CurieWeiss.thermodynamicSlope,hroot,sub_self]
    have hsub : uIcc (CurieWeiss.Physical.s p) y ⊆ Icc (-1:ℝ) 1 :=
      uIcc_subset_Icc ⟨by linarith only [hs.1],hs.2.le⟩
        ⟨by linarith only [hy0],hyphysical.le⟩
    have hint : IntervalIntegrable (CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p))
        volume (CurieWeiss.Physical.s p) y :=
      ((CurieWeiss.continuousOn_reducedSlope (CurieWeiss.Physical.beta p)).mono hsub).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope
        (CurieWeiss.Physical.beta p) u (by
          rw [uIcc_of_le hsy] at hu
          exact ⟨by linarith only [hu.1,hs.1],lt_of_le_of_lt hu.2 hyphysical⟩)) hint
    have hzbound (u : ℝ) (hu : u ∈ uIoc (CurieWeiss.Physical.s p) y) :
        |CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) u| ≤ 6*p.delta*(1/(p.N:ℝ)) := by
      have huu := uIoc_subset_uIcc hu
      rw [uIcc_of_le hsy] at huu
      have hu0 : 0 ≤ u := hs.1.le.trans huu.1
      have hucentral : |u| ≤ 2*Real.sqrt p.delta := by
        rw [abs_of_nonneg hu0]
        exact huu.2.trans hycentral
      have hsc : |CurieWeiss.Physical.s p| ≤ 2*Real.sqrt p.delta := by
        rw [abs_of_pos hs.1]
        linarith only [hscentral,hr]
      have hlip := CurieWeiss.Physical.centered_thermodynamicSlope_lipschitz p
        (CurieWeiss.Physical.s p) u hsc hucentral
      rw [hfzero,sub_zero] at hlip
      have huf : |CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) u| ≤
          6*p.delta*(1/(p.N:ℝ)) := by
        have hdist : |u-CurieWeiss.Physical.s p| ≤ 1/(p.N:ℝ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr huu.1)]
          linarith only [huu.2,hyround]
        exact hlip.trans (mul_le_mul_of_nonneg_left hdist
          (mul_nonneg (by norm_num) p.delta_pos.le))
      rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) u
        ⟨by linarith only [hu0],lt_of_le_of_lt huu.2 hyphysical⟩]
      exact (CurieWeiss.Physical.centered_tanh_abs_bounds _).1.trans huf
    have hnorm : |∫ u in CurieWeiss.Physical.s p..y,
        CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) u| ≤
          (6*p.delta*(1/(p.N:ℝ)))*|y-CurieWeiss.Physical.s p| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (f := CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p))
          (a := CurieWeiss.Physical.s p) (b := y)
          (fun u hu => by simpa only [Real.norm_eq_abs] using hzbound u hu))
    have hdist : |y-CurieWeiss.Physical.s p| ≤ 1/(p.N:ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsy)]
      linarith only [hyround]
    have hnorm2 := hnorm.trans (mul_le_mul_of_nonneg_left hdist
      (mul_nonneg (mul_nonneg (by norm_num) p.delta_pos.le) hinv0))
    change (∫ u in CurieWeiss.Physical.s p..y,
      CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) u) =
        L p y-L p (CurieWeiss.Physical.s p) at hFTC
    rw [hFTC] at hnorm2
    have htail : L p y-L p (CurieWeiss.Physical.s p) ≤
        p.delta*CurieWeiss.Physical.s p^2/24 := by
      have hlin := (le_abs_self (L p y-L p (CurieWeiss.Physical.s p))).trans hnorm2
      have hsqmul := mul_le_mul_of_nonneg_left hinvsq p.delta_pos.le
      nlinarith only [hlin,hsqmul]
    have hbase := limiting_saddle_below_s p (CurieWeiss.Physical.s p) ⟨hs.1.le,le_rfl⟩
    have hy2mul := mul_le_mul_of_nonneg_left hy2 p.delta_pos.le
    nlinarith only [htail,hbase,hy2mul]

open CurieWeiss.Physical

private theorem profile_exact_amplitude_cosh_identity (p : Parameters) (x : ℝ)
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
    exact (hyperbolic_amplitude_base (beta p) x hx).symm
  have hsinh : b * Real.sinh f = (x - t) * H := by
    exact (hyperbolic_amplitude_sinh (beta p) x hx).symm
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


private theorem profile_cosh_quadratic_remainder (f : ℝ) (hf : |f| ≤ 1) :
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

private theorem profile_inverse_amplitude_ratio_error (b Q t f : ℝ)
    (hb : (1 / 2 : ℝ) ≤ b) (hQ0 : 0 ≤ Q) (hQhalf : Q ≤ 1 / 2)
    (ht : |t| ≤ 1) (hf : |f| ≤ 1) :
    |(1 - Q ^ 2 * t ^ 2) /
        (b * ((1 + Q) * (Real.cosh f + Q * t * Real.sinh f))) - b⁻¹| ≤
      4 * f ^ 2 + 24 * Q := by
  let ch : ℝ := Real.cosh f
  let sh : ℝ := Real.sinh f
  let L : ℝ := (1 + Q) * (ch + Q * t * sh)
  let d : ℝ := 1 - Q ^ 2 * t ^ 2
  obtain ⟨hcherr, hch2, hsh⟩ := profile_cosh_quadratic_remainder f hf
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

/-- Actual inverse-speed amplitude estimate on the complete approved /3 window.
No local slope estimate is assumed: it is produced from the widened 3√δ lemma. -/
private theorem inverse_amplitude_full_well_window
    (p : Parameters) (hK : 1 ≤ K p) (x : ℝ)
    (hx : |x + s p| ≤ Real.sqrt p.delta / 3) :
    |(CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ -
        (Real.sqrt (1 - x ^ 2))⁻¹| ≤
      1024 * (1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2) := by
  have hd : 0 < p.delta := p.delta_pos
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hr0 := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt hd.le
  have hs := s_mem_Ioo p
  have hs2 := (s_bounds p).2
  have hsb : s p ≤ (7 / 4 : ℝ) * Real.sqrt p.delta := by
    nlinarith only [hr0, hr2, hs.1, hs2]
  have hrsmall : Real.sqrt p.delta ≤ 1 / 10 := by
    nlinarith only [hr0, hr2, p.delta_le]
  have hxa := abs_le.mp hx
  have hxb : |x| ≤ 3 * Real.sqrt p.delta := by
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
  have hcenter : |-s p| ≤ 3 * Real.sqrt p.delta := by
    rw [abs_neg, abs_of_pos hs.1]
    linarith only [hsb, hr0]
  have hfbound := central_three_lipschitz p (-s p) x hcenter hxb
  have hzcenter : CurieWeiss.thermodynamicSlope (beta p) (-s p) = 0 :=
    centered_thermodynamicSlope_zero p (-s p) (Or.inl rfl)
  rw [hzcenter, sub_zero, sub_neg_eq_add] at hfbound
  have hf : |CurieWeiss.thermodynamicSlope (beta p) x| ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hx (show 0 ≤ 12 * p.delta by positivity)
    have Hd := mul_le_mul p.delta_le hrsmall hr0 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    nlinarith only [hfbound, H, Hd]
  have hf2 : CurieWeiss.thermodynamicSlope (beta p) x ^ 2 ≤
      144 * p.delta ^ 2 * |x + s p| ^ 2 := by
    have H := pow_le_pow_left₀
      (abs_nonneg (CurieWeiss.thermodynamicSlope (beta p) x)) hfbound 2
    rw [sq_abs] at H
    nlinarith only [H]
  have hβ : 0 ≤ beta p := by dsimp only [beta]; linarith only [p.delta_pos]
  have hβ2 : beta p ≤ 2 := by dsimp only [beta]; linarith only [p.delta_le]
  have hq0 : 0 ≤ q p := (centered_q_bounds p hK).1
  have hqhalf : q p ≤ 1 / 2 :=
    (centered_q_bounds p hK).2.1.trans (by norm_num)
  have hqN : q p ≤ 2 / (p.N : ℝ) :=
    (CurieWeiss.tanh_le_self _ (div_nonneg hβ hn.le)).trans
      (div_le_div_of_nonneg_right hβ2 hn.le)
  have ht : |CurieWeiss.localTanh (beta p) x| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hratio := profile_inverse_amplitude_ratio_error (Real.sqrt (1 - x ^ 2))
    (q p) (CurieWeiss.localTanh (beta p) x)
    (CurieWeiss.thermodynamicSlope (beta p) x) hbhalf hq0 hqhalf ht hf
  have hidentity := profile_exact_amplitude_cosh_identity p x hxi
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
    _ ≤ 1024 * (1 / (p.N : ℝ) + p.delta ^ 2 * |x + s p| ^ 2) := by
      have H0 : 0 ≤ p.delta ^ 2 * |x + s p| ^ 2 := by positivity
      have HN : 0 ≤ 1 / (p.N : ℝ) := (one_div_pos.mpr hn).le
      simp only [div_eq_mul_inv, one_mul] at hqN HN ⊢
      nlinarith only [hf2, hqN, H0, HN]


open Filter
open scoped Topology
private theorem well_exp_derivatives_raw
    (n β v0 x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope β
    let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - β
    let E : ℝ → ℝ := fun y => Real.exp (-(n * (CurieWeiss.entropyPotential β y - v0)))
    HasDerivAt E (-n * T x * E x) x ∧
    HasDerivAt (deriv E) ((n ^ 2 * T x ^ 2 - n * Q x) * E x) x := by
  let T : ℝ → ℝ := CurieWeiss.thermodynamicSlope β
  let Q : ℝ → ℝ := fun y => 1 / (1 - y ^ 2) - β
  let E : ℝ → ℝ := fun y => Real.exp (-(n * (CurieWeiss.entropyPotential β y - v0)))
  change HasDerivAt E (-n * T x * E x) x ∧
    HasDerivAt (deriv E) ((n ^ 2 * T x ^ 2 - n * Q x) * E x) x
  have hE (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt E (-n * T y * E y) y := by
    have h := ((((CurieWeiss.hasDerivAt_entropyPotential β y hy).sub_const
      v0).const_mul n).neg).exp
    apply h.congr_deriv
    change E y * -(n * T y) = -n * T y * E y
    ring
  have hT : HasDerivAt T (Q x) x := by
    convert (CurieWeiss.hasDerivAt_artanh_exact x hx).sub
      ((hasDerivAt_id x).const_mul β) using 1
    · rfl
    · simp only [Q, mul_one]
  have hlocal : deriv E =ᶠ[𝓝 x] (fun y => -n * T y * E y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hE y hy).deriv
  have hraw := ((hT.const_mul (-n)).mul (hE x hx)).congr_of_eventuallyEq hlocal
  refine ⟨hE x hx, ?_⟩
  convert hraw using 1 <;> ring

/-- Literal uncut well-profile first and second derivative identities.
The center value v0 is a scalar parameter, so it introduces no false root premise. -/
private theorem uncut_well_profile_derivatives
    (n β v0 x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let R : ℝ := Real.sqrt (1 - x ^ 2)
    let f : ℝ := CurieWeiss.thermodynamicSlope β x
    let fp : ℝ := 1 / (1 - x ^ 2) - β
    let e : ℝ := Real.exp (-(n * (CurieWeiss.entropyPotential β x - v0)))
    let g : ℝ → ℝ := fun y => (Real.sqrt (1 - y ^ 2))⁻¹ *
      Real.exp (-(n * (CurieWeiss.entropyPotential β y - v0)))
    HasDerivAt g ((x / R ^ 3 - n * R⁻¹ * f) * e) x ∧
    HasDerivAt (deriv g)
      (((1 + 2 * x ^ 2) / R ^ 5 - 2 * n * (x / R ^ 3) * f +
        R⁻¹ * (n ^ 2 * f ^ 2 - n * fp)) * e) x := by
  let A : ℝ → ℝ := fun y => (Real.sqrt (1 - y ^ 2))⁻¹
  let E : ℝ → ℝ := fun y => Real.exp (-(n * (CurieWeiss.entropyPotential β y - v0)))
  let g : ℝ → ℝ := fun y => A y * E y
  have hA := CurieWeiss.Physical.actual_well_amplitude_derivatives x hx
  have hE := well_exp_derivatives_raw n β v0 x hx
  have hfirst (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt g (deriv A y * E y + A y * deriv E y) y := by
    exact ((CurieWeiss.Physical.actual_well_amplitude_derivatives y hy).1.mul
      (well_exp_derivatives_raw n β v0 y hy).1).congr_deriv
        (by rw [(CurieWeiss.Physical.actual_well_amplitude_derivatives y hy).1.deriv,
          (well_exp_derivatives_raw n β v0 y hy).1.deriv])
  have hlocal : deriv g =ᶠ[𝓝 x]
      (fun y => deriv A y * E y + A y * deriv E y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hfirst y hy).deriv
  have hsecond := ((hA.2.mul hE.1).add (hA.1.mul hE.2)).congr_of_eventuallyEq hlocal
  dsimp only at hA hE hsecond ⊢
  refine ⟨?_, ?_⟩
  · convert hA.1.mul hE.1 using 1 <;> ring
  · rw [hA.1.deriv, hE.1.deriv] at hsecond
    convert hsecond using 1 <;> ring

/-- Scalar algebra only: the inputs are to be supplied by the actual amplitude,
the proved local entropy slope bounds, and the width identity. -/
private theorem normalized_well_second_bound
    (w M a0 a1 a2 v q u : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 ≤ M)
    (ha0 : |a0| ≤ M) (ha1 : |a1| ≤ M) (ha2 : |a2| ≤ M)
    (hv : |v| ≤ 12 * |u|) (hq : |q| ≤ 12) :
    |w ^ 2 * a2 - 2 * w * a1 * v + a0 * (v ^ 2 - q)| ≤
      200 * M * (1 + u ^ 2) := by
  have hw2 : w ^ 2 ≤ 1 := by nlinarith only [hw0, hw1]
  have h0 : |w ^ 2 * a2| ≤ M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    exact (mul_le_mul_of_nonneg_left ha2 (sq_nonneg w)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hw2 hM])
  have h1 : |2 * w * a1 * v| ≤ 24 * M * |u| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hw0]
    have hwa : w * |a1| ≤ M :=
      (mul_le_mul_of_nonneg_left ha1 hw0).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 hM)
    have h := mul_le_mul hwa hv (abs_nonneg v) hM
    nlinarith only [h]
  have hv2 : v ^ 2 ≤ 144 * u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [mul_pow, sq_abs] at h
    exact h
  have hinner : |v ^ 2 - q| ≤ 144 * u ^ 2 + 12 := by
    calc
      _ ≤ |v ^ 2| + |q| := abs_sub _ _
      _ = v ^ 2 + |q| := by rw [abs_of_nonneg (sq_nonneg v)]
      _ ≤ _ := add_le_add hv2 hq
  have h2 : |a0 * (v ^ 2 - q)| ≤ M * (144 * u ^ 2 + 12) := by
    rw [abs_mul]
    exact mul_le_mul ha0 hinner (abs_nonneg _) hM
  have hsum : |w ^ 2 * a2 - 2 * w * a1 * v + a0 * (v ^ 2 - q)| ≤
      M + 24 * M * |u| + M * (144 * u ^ 2 + 12) := by
    calc
      _ ≤ |w ^ 2 * a2 - 2 * w * a1 * v| + |a0 * (v ^ 2 - q)| := abs_add_le _ _
      _ ≤ (|w ^ 2 * a2| + |2 * w * a1 * v|) + |a0 * (v ^ 2 - q)| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add h0 h1) h2
  have hu : |u| ≤ 1 + u ^ 2 := by
    nlinarith only [sq_nonneg (|u| - 1), sq_abs u]
  have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 24 * M)
  have hMu : 0 ≤ M * u ^ 2 := mul_nonneg hM (sq_nonneg u)
  nlinarith only [hsum, hm, hM, hMu]

/-- Gaussian second-derivative cost for the literal well-profile coefficient.
The only scaling input is w² n δ = 1; no smallness of n δ⁵ is assumed. -/
private theorem well_second_gaussian_cost
    (n δ w M a0 a1 a2 f fp E c d : ℝ)
    (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hscale : w ^ 2 * n * δ = 1) (hM : 0 ≤ M)
    (ha0 : |a0| ≤ M) (ha1 : |a1| ≤ M) (ha2 : |a2| ≤ M)
    (hf : |f| ≤ 12 * δ * |d|) (hfp : |fp| ≤ 12 * δ)
    (hE0 : 0 ≤ E) (hE : E ≤ Real.exp (-c * (d / w) ^ 2)) :
    w ^ 2 * |(a2 - 2 * n * a1 * f + a0 * (n ^ 2 * f ^ 2 - n * fp)) * E| ≤
      200 * M * (1 + (d / w) ^ 2) * Real.exp (-c * (d / w) ^ 2) := by
  have hdiv : w * n * δ = 1 / w := by
    apply (eq_div_iff hw.ne').2
    nlinarith only [hscale]
  have hv : |w * n * f| ≤ 12 * |d / w| := by
    calc
      _ = (w * n) * |f| := by rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_nonneg hn]
      _ ≤ (w * n) * (12 * δ * |d|) :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hw.le hn)
      _ = 12 * (w * n * δ) * |d| := by ring
      _ = 12 * |d / w| := by rw [hdiv, abs_div, abs_of_pos hw]; ring
  have hq : |w ^ 2 * n * fp| ≤ 12 := by
    calc
      _ = (w ^ 2 * n) * |fp| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_of_nonneg hn]
      _ ≤ (w ^ 2 * n) * (12 * δ) :=
        mul_le_mul_of_nonneg_left hfp (mul_nonneg (sq_nonneg w) hn)
      _ = 12 * (w ^ 2 * n * δ) := by ring
      _ = 12 := by rw [hscale]; ring
  have hcoef := normalized_well_second_bound w M a0 a1 a2
    (w * n * f) (w ^ 2 * n * fp) (d / w) hw.le hw1 hM ha0 ha1 ha2 hv hq
  have hpoly : w ^ 2 *
      (a2 - 2 * n * a1 * f + a0 * (n ^ 2 * f ^ 2 - n * fp)) =
      w ^ 2 * a2 - 2 * w * a1 * (w * n * f) +
        a0 * ((w * n * f) ^ 2 - w ^ 2 * n * fp) := by ring
  have hscaled : w ^ 2 *
      |a2 - 2 * n * a1 * f + a0 * (n ^ 2 * f ^ 2 - n * fp)| ≤
      200 * M * (1 + (d / w) ^ 2) := by
    rw [← abs_of_nonneg (sq_nonneg w), ← abs_mul, hpoly]
    exact hcoef
  rw [abs_mul, abs_of_nonneg hE0, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hscaled hE0).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))

private theorem profile_width_facts (p : Parameters) (hK : 1 ≤ K p) :
    0 < w p ∧ w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) ∧
      w p ^ 2 * (p.N : ℝ) * p.delta = 1 ∧ w p ≤ 1 := by
  have hn : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hnd := mul_pos hn p.delta_pos
  have hw : 0 < w p := by
    change 0 < 1 / Real.sqrt ((p.N : ℝ) * p.delta)
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hnd)
  have hw2 : w p ^ 2 = 1 / ((p.N : ℝ) * p.delta) := by
    dsimp only [w]
    rw [one_div_pow, Real.sq_sqrt hnd.le]
  have hscl : w p ^ 2 * (p.N : ℝ) * p.delta = 1 := by
    rw [hw2]
    field_simp [hn.ne', p.delta_pos.ne']
  have hd : p.delta ^ 2 ≤ p.delta := by nlinarith only [p.delta_pos, p.delta_le]
  have hm := mul_le_mul_of_nonneg_left hd hn.le
  have hnd1 : 1 ≤ (p.N : ℝ) * p.delta := hK.trans hm
  have hw21 : w p ^ 2 ≤ 1 := by
    rw [hw2]
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hnd1
  exact ⟨hw, hw2, hscl, by nlinarith only [hw21, hw]⟩

private theorem profile_quadratic_scale (p : Parameters) (hK : 1 ≤ K p) (d : ℝ) :
    p.delta ^ 2 * d ^ 2 = p.delta / (p.N : ℝ) * (d / w p) ^ 2 := by
  have hn : (p.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.N_pos : (0 : ℝ) < p.N).ne'
  rw [div_pow, (profile_width_facts p hK).2.1]
  field_simp [hn, p.delta_pos.ne'] <;> ring

private theorem profile_quartic_scale (p : Parameters) (hK : 1 ≤ K p) (d : ℝ) :
    (p.N : ℝ) * p.delta ^ 3 * d ^ 4 =
      p.delta / (p.N : ℝ) * (d / w p) ^ 4 := by
  have hn : (p.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.N_pos : (0 : ℝ) < p.N).ne'
  have hw4 : w p ^ 4 = (1 / ((p.N : ℝ) * p.delta)) ^ 2 := by
    rw [show w p ^ 4 = (w p ^ 2) ^ 2 by ring, (profile_width_facts p hK).2.1]
  rw [div_pow, hw4]
  field_simp [hn, p.delta_pos.ne'] <;> ring

private theorem scaled_V_identity (p : Parameters) (x : Coordinate) :
    (p.N : ℝ) * V p x = (p.N : ℝ) * L p x.val +
      CurieWeiss.Hybrid.finiteResidual p x + Real.log (H p x) := by
  change (p.N : ℝ) * V p x = (p.N : ℝ) * L p x.val +
    ((p.N : ℝ) * (V p x - L p x.val) - Real.log (H p x)) + Real.log (H p x)
  ring

private theorem scaled_wellU_identity (p : Parameters) :
    (p.N : ℝ) * wellU p = (p.N : ℝ) * L p (s p) +
      CurieWeiss.Hybrid.finiteResidual p (wellCoordinate p) := by
  have hn : (p.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.N_pos : (0 : ℝ) < p.N).ne'
  have h := CurieWeiss.Hybrid.adjusted_eq_limiting_add_residual p (wellCoordinate p)
  change wellU p = L p (s p) + CurieWeiss.Hybrid.finiteResidual p (wellCoordinate p) / (p.N : ℝ) at h
  rw [h]
  field_simp [hn] <;> ring

private theorem saddle_density_exact (p : Parameters) (x : Coordinate) :
    CurieWeiss.Hybrid.saddleDiffusion p x =
      H p x * Real.exp (CurieWeiss.Hybrid.finiteResidual p x) *
        Real.exp ((p.N : ℝ) * L p x.val) := by
  change Real.exp ((p.N : ℝ) * V p x) = _
  rw [scaled_V_identity, Real.exp_add, Real.exp_add,
    Real.exp_log (show 0 < H p x from Real.cosh_pos _)]
  ring

private theorem well_density_exact (p : Parameters) (x : Coordinate) :
    CurieWeiss.Hybrid.wellDiffusion p x =
      (a p x * H p x)⁻¹ *
        Real.exp (CurieWeiss.Hybrid.finiteResidual p (wellCoordinate p) -
          CurieWeiss.Hybrid.finiteResidual p x) *
        Real.exp (-((p.N : ℝ) * (L p x.val - L p (s p)))) := by
  change Real.exp ((p.N : ℝ) * wellU p) * (a p x)⁻¹ *
    Real.exp (-((p.N : ℝ) * V p x)) = _
  rw [scaled_wellU_identity, scaled_V_identity,
    show -((p.N : ℝ) * (L p x.val - L p (s p))) =
      (p.N : ℝ) * L p (s p) - (p.N : ℝ) * L p x.val by ring]
  simp only [Real.exp_add, Real.exp_sub, Real.exp_neg,
    Real.exp_log (show 0 < H p x from Real.cosh_pos _), mul_inv_rev, div_eq_mul_inv]
  ring

private theorem residualRaw_even (p : Parameters) (x : ℝ) :
    residualRaw p (-x) = residualRaw p x := by
  simp only [residualRaw, primitive_even, CurieWeiss.exactPotential_even,
    mul_neg, Real.cosh_neg]

private theorem profile_exp_difference_le_abs_difference (a b : ℝ) :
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

/-- A one-sided upper bound already suffices for the shifted exponential error. -/
private theorem shifted_exp_error_of_le (e B : ℝ) (he : e ≤ B) :
    |Real.exp e - 1| ≤ (Real.exp B + 1) * |e| := by
  have h := profile_exp_difference_le_abs_difference e 0
  simp only [Real.exp_zero, sub_zero] at h
  calc
    _ ≤ |e| * (Real.exp e + 1) := h
    _ ≤ |e| * (Real.exp B + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.mpr he) le_rfl)
        (abs_nonneg e)
    _ = _ := by ring

private theorem shifted_exp_error_of_abs_le (e B : ℝ) (he : |e| ≤ B) :
    |Real.exp e - 1| ≤ (Real.exp B + 1) * |e| :=
  shifted_exp_error_of_le e B ((le_abs_self e).trans he)

/-- Conditional scalar assembly only. Actual profile amplitudes, exponent
differences, and both Gaussian envelopes must be produced by the root proof. -/
private theorem profile_pair_gaussian_comparison
    (n C1 C2 M c u α A v r : ℝ)
    (hn : 0 < n) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hM : 0 ≤ M)
    (hα : |α - A| ≤ C1 / n * (1 + u ^ 2)) (hA : |A| ≤ M)
    (hv : Real.exp v ≤ Real.exp (-c * u ^ 2))
    (hr : Real.exp r ≤ Real.exp (-c * u ^ 2))
    (hvr : |v - r| ≤ C2 / n * u ^ 4) :
    |α * Real.exp v - A * Real.exp r| ≤
      (2 * C1 + 2 * M * C2) / n * (1 + u ^ 4) *
        Real.exp (-c * u ^ 2) := by
  let G : ℝ := Real.exp (-c * u ^ 2)
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hC1n : 0 ≤ C1 / n := div_nonneg hC1 hn.le
  have hC2n : 0 ≤ C2 / n := div_nonneg hC2 hn.le
  have hpoly2 : 0 ≤ 1 + u ^ 2 := by positivity
  have hpoly4 : 0 ≤ u ^ 4 := by positivity
  have hdiff : |Real.exp v - Real.exp r| ≤ (C2 / n * u ^ 4) * (2 * G) := by
    calc
      _ ≤ |v - r| * (Real.exp v + Real.exp r) :=
        profile_exp_difference_le_abs_difference v r
      _ ≤ (C2 / n * u ^ 4) * (2 * G) :=
        mul_le_mul hvr (by dsimp only [G]; linarith only [hv, hr])
          (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (mul_nonneg hC2n hpoly4)
  have hterm1 : |(α - A) * Real.exp v| ≤ (C1 / n * (1 + u ^ 2)) * G := by
    rw [abs_mul, abs_of_pos (Real.exp_pos v)]
    exact mul_le_mul hα hv (Real.exp_pos _).le (mul_nonneg hC1n hpoly2)
  have hterm2 : |A * (Real.exp v - Real.exp r)| ≤
      M * ((C2 / n * u ^ 4) * (2 * G)) := by
    rw [abs_mul]
    exact mul_le_mul hA hdiff (abs_nonneg _) hM
  have hsplit : α * Real.exp v - A * Real.exp r =
      (α - A) * Real.exp v + A * (Real.exp v - Real.exp r) := by ring
  have hsum : |α * Real.exp v - A * Real.exp r| ≤
      (C1 / n * (1 + u ^ 2)) * G + M * ((C2 / n * u ^ 4) * (2 * G)) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hu : 1 + u ^ 2 ≤ 2 * (1 + u ^ 4) := by
    nlinarith only [sq_nonneg (u ^ 2 - 1), hpoly4]
  have hcoeff1 : C1 / n * (1 + u ^ 2) ≤ (2 * C1) / n * (1 + u ^ 4) := by
    calc
      _ ≤ C1 / n * (2 * (1 + u ^ 4)) := mul_le_mul_of_nonneg_left hu hC1n
      _ = _ := by ring
  have hcost1 := mul_le_mul_of_nonneg_right hcoeff1 hG
  have hcost2 : M * ((C2 / n * u ^ 4) * (2 * G)) ≤
      (2 * M * C2) / n * (1 + u ^ 4) * G := by
    have h := mul_le_mul_of_nonneg_left
      (show u ^ 4 ≤ 1 + u ^ 4 by linarith)
      (show 0 ≤ 2 * M * (C2 / n) * G by positivity)
    convert h using 1 <;> ring
  calc
    _ ≤ (C1 / n * (1 + u ^ 2)) * G + M * ((C2 / n * u ^ 4) * (2 * G)) := hsum
    _ ≤ ((2 * C1) / n * (1 + u ^ 4)) * G +
        (2 * M * C2) / n * (1 + u ^ 4) * G := add_le_add hcost1 hcost2
    _ = _ := by dsimp only [G]; ring


                                                                           
-- Root is sole compiler. No production source was edited.

private theorem profile_scaled_square (p : Parameters) (hK : 1 ≤ K p) (d : ℝ) :
    (p.N:ℝ)*p.delta*d^2 = (d/w p)^2 := by
  have hn : (p.N:ℝ) ≠ 0 := (Nat.cast_pos.mpr p.N_pos : (0:ℝ)<p.N).ne'
  rw [div_pow,(profile_width_facts p hK).2.1]
  field_simp [hn,p.delta_pos.ne']

private theorem profile_well_geometry (p : Parameters) (x : CurieWeiss.Hybrid.WellCoordinate p) :
    |(-s p)| ≤ 3*Real.sqrt p.delta ∧ |x.val.val| ≤ 3*Real.sqrt p.delta ∧
      x.val.val < 0 ∧ |x.val.val+s p| ≤ 1 := by
  have hs := s_mem_Ioo p
  have hs2 := (s_bounds p).2
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hsbd : s p ≤ 2*Real.sqrt p.delta := by
    nlinarith only [hs2,hs.1,hr,hr2]
  have hxx := abs_le.mp x.property
  have hcentral : |x.val.val| ≤ 3*Real.sqrt p.delta := by
    apply abs_le.mpr
    constructor <;> linarith only [hxx.1,hxx.2,hsbd,hs.1,hr]
  have hrbd : Real.sqrt p.delta ≤ 1 := by
    nlinarith only [hr,hr2,p.delta_le]
  refine ⟨?_,hcentral,well_window_negative p x.val.val x.property,?_⟩
  · rw [abs_neg,abs_of_pos hs.1]
    linarith only [hsbd,hr]
  · exact x.property.trans (by linarith only [hrbd])

private theorem profile_saddle_geometry (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x : Coordinate) (hxlo : position p i.val ≤ x.val) (hxhi : x.val ≤ 0) :
    |x.val| ≤ 2*Real.sqrt p.delta ∧ |x.val| ≤ 1/2 ∧
      -x.val ≤ s p+1/(p.N:ℝ) ∧ |x.val| ≤ 1 := by
  have hcentral := (CurieWeiss.Physical.centered_source_endpoints p i hK x.val 0
    (Or.inr ⟨rfl,hxlo,hxhi⟩)).2
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hhalf : |x.val| ≤ 1/2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg x.val) hcentral 2
    nlinarith only [hp,hr2,p.delta_le,abs_nonneg x.val]
  have hround := (abs_le.mp (initial_rounding p i)).1
  have hroundx : -x.val ≤ s p+1/(p.N:ℝ) := by linarith only [hround,hxlo]
  exact ⟨hcentral,hhalf,hroundx,hhalf.trans (by norm_num)⟩

private theorem profile_normalized_phase (p : Parameters) (hK : 1 ≤ K p)
    (a b : ℝ) (ha : |a| ≤ 3*Real.sqrt p.delta) (hb : |b| ≤ 3*Real.sqrt p.delta)
    (hzero : CurieWeiss.thermodynamicSlope (beta p) a = 0) :
    (p.N:ℝ)*|(L p b-CurieWeiss.entropyPotential (beta p) b)-
      (L p a-CurieWeiss.entropyPotential (beta p) a)| ≤
        576*p.delta/(p.N:ℝ)*((b-a)/w p)^4 := by
  have h := mul_le_mul_of_nonneg_left
    (centered_limiting_phase_quartic p a b ha hb hzero) (Nat.cast_nonneg p.N : (0:ℝ)≤p.N)
  have heq : (p.N:ℝ)*(576*p.delta^3*|b-a|^4) =
      576*p.delta/(p.N:ℝ)*((b-a)/w p)^4 := by
    have habs : |b-a|^4 = (b-a)^4 := by
      calc
        _ = (|b-a|^2)^2 := by ring
        _ = ((b-a)^2)^2 := by rw [sq_abs]
        _ = (b-a)^4 := by ring
    rw [habs]
    calc
      _ = 576*((p.N:ℝ)*p.delta^3*(b-a)^4) := by ring
      _ = _ := by rw [profile_quartic_scale p hK]; ring
  exact h.trans_eq heq

private theorem profile_normalized_residual (p : Parameters) (hK : 1 ≤ K p)
    (a b : ℝ) (ha : |a| ≤ 3*Real.sqrt p.delta) (hb : |b| ≤ 3*Real.sqrt p.delta)
    (hzero : CurieWeiss.thermodynamicSlope (beta p) a = 0) (hd : |b-a| ≤ 1) :
    |residualRaw p b-residualRaw p a| ≤
      300/(p.N:ℝ)*(1+p.delta*((b-a)/w p)^2) := by
  have h := centered_residual_variation p hK a b ha hb hzero
  have hn : 0 < (p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hd3 : |b-a|^3 ≤ |b-a|^2 := by
    have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg |b-a|)
    nlinarith only [hm]
  have hfirst := mul_le_mul_of_nonneg_left hd3
    (by positivity : 0 ≤ 288*p.delta^2)
  have hsecond := mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 10/(p.N:ℝ))
  have hrough : |residualRaw p b-residualRaw p a| ≤
      288*p.delta^2*(b-a)^2+10/(p.N:ℝ) := by
    rw [sq_abs] at hfirst
    nlinarith only [h,hfirst,hsecond]
  have hscl := profile_quadratic_scale p hK (b-a)
  have hnorm : 288*p.delta^2*(b-a)^2+10/(p.N:ℝ) =
      288*(p.delta/(p.N:ℝ)*((b-a)/w p)^2)+10/(p.N:ℝ) := by
    rw [show 288*p.delta^2*(b-a)^2 = 288*(p.delta^2*(b-a)^2) by ring,hscl]
  rw [hnorm] at hrough
  have hnon : 0 ≤ p.delta/(p.N:ℝ)*((b-a)/w p)^2 :=
    mul_nonneg (div_nonneg p.delta_pos.le hn.le) (sq_nonneg _)
  have hinv : 0 ≤ 1/(p.N:ℝ) := (one_div_pos.mpr hn).le
  simp only [div_eq_mul_inv, one_mul] at hrough hnon hinv ⊢
  nlinarith only [hrough,hnon,hinv]

private theorem profile_well_normalized_bounds (p : Parameters) (hK : 1 ≤ K p)
    (x : CurieWeiss.Hybrid.WellCoordinate p) :
    (p.N:ℝ)*|(L p x.val.val-L p (s p))-
      (CurieWeiss.entropyPotential (beta p) x.val.val-CurieWeiss.entropyPotential (beta p) (s p))| ≤
        576*p.delta/(p.N:ℝ)*((x.val.val+s p)/w p)^4 ∧
    |residualRaw p x.val.val-residualRaw p (s p)| ≤
      300/(p.N:ℝ)*(1+p.delta*((x.val.val+s p)/w p)^2) := by
  obtain ⟨ha,hb,_,hd⟩ := profile_well_geometry p x
  have hzero := CurieWeiss.Physical.centered_thermodynamicSlope_zero p (-s p) (Or.inl rfl)
  have hp := profile_normalized_phase p hK (-s p) x.val.val ha hb hzero
  have he := profile_normalized_residual p hK (-s p) x.val.val ha hb hzero
    (by simpa only [sub_neg_eq_add] using hd)
  have hpar : L p (-s p) = L p (s p) := primitive_even (beta p) (s p)
  rw [hpar,CurieWeiss.entropyPotential_even,sub_neg_eq_add] at hp
  rw [residualRaw_even,sub_neg_eq_add] at he
  constructor
  · have heq : (L p x.val.val-L p (s p))-
        (CurieWeiss.entropyPotential (beta p) x.val.val-CurieWeiss.entropyPotential (beta p) (s p)) =
      (L p x.val.val-CurieWeiss.entropyPotential (beta p) x.val.val)-
        (L p (s p)-CurieWeiss.entropyPotential (beta p) (s p)) := by ring
    rw [heq]
    exact hp
  · exact he

private theorem profile_saddle_normalized_bounds (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x : Coordinate) (hxlo : position p i.val ≤ x.val) (hxhi : x.val ≤ 0) :
    (p.N:ℝ)*|L p x.val-CurieWeiss.entropyPotential (beta p) x.val| ≤
      576*p.delta/(p.N:ℝ)*(x.val/w p)^4 ∧
    |residualRaw p x.val| ≤ 300/(p.N:ℝ)*(1+p.delta*(x.val/w p)^2) := by
  obtain ⟨hcentral,_,_,hd⟩ := profile_saddle_geometry p hK i x hxlo hxhi
  have hr := Real.sqrt_nonneg p.delta
  have ha : |(0:ℝ)| ≤ 3*Real.sqrt p.delta := by
    simpa only [abs_zero] using mul_nonneg (by norm_num : (0:ℝ)≤3) hr
  have hb : |x.val| ≤ 3*Real.sqrt p.delta := by linarith only [hcentral,hr]
  have hzero : CurieWeiss.thermodynamicSlope (beta p) 0 = 0 := by
    simp only [CurieWeiss.thermodynamicSlope,Real.artanh_zero,mul_zero,sub_self]
  have hp := profile_normalized_phase p hK 0 x.val ha hb hzero
  have he := profile_normalized_residual p hK 0 x.val ha hb hzero
    (by simpa only [sub_zero] using hd)
  have hL0 : L p 0 = 0 := by simp [L]
  have hE0 : residualRaw p 0 = 0 := by
    simp [residualRaw,CurieWeiss.exactPotential_zero]
  constructor
  · simpa only [hL0,CurieWeiss.entropyPotential_zero,sub_self,sub_zero] using hp
  · simpa only [hE0,sub_zero] using he

private theorem profile_well_gaussians (p : Parameters) (hK : 1 ≤ K p)
    (x : Coordinate) (hxneg : x.val ≤ 0) :
    Real.exp (-((p.N:ℝ)*(L p x.val-L p (s p)))) ≤
      Real.exp (-(1/192:ℝ)*((x.val+s p)/w p)^2) ∧
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x.val-
      CurieWeiss.entropyPotential (beta p) (s p)))) ≤
      Real.exp (-(1/192:ℝ)*((x.val+s p)/w p)^2) := by
  have hy : -x.val ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr hxneg,by linarith only [x.property.1]⟩
  have hL := limiting_gap_global_positive p (-x.val) hy
  have hpar : L p (-x.val) = L p x.val := primitive_even (beta p) x.val
  rw [hpar] at hL
  have hdist : (-x.val-s p)^2 = (x.val+s p)^2 := by ring
  rw [hdist] at hL
  have hF := (CurieWeiss.Physical.entropy_phase_localization p x.val x.property.1 hxneg).2
  change (p.delta/6)*(x.val+s p)^2 ≤ CurieWeiss.entropyPotential (beta p) x.val-
    CurieWeiss.entropyPotential (beta p) (s p) at hF
  have hn : 0 ≤ (p.N:ℝ) := Nat.cast_nonneg p.N
  have hLn := mul_le_mul_of_nonneg_left hL hn
  have hFn := mul_le_mul_of_nonneg_left hF hn
  have hscl := profile_scaled_square p hK (x.val+s p)
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith only [hLn,hscl]
  · apply Real.exp_le_exp.mpr
    have hnon : 0 ≤ (p.N:ℝ)*p.delta*(x.val+s p)^2 :=
      mul_nonneg (mul_nonneg hn p.delta_pos.le) (sq_nonneg _)
    nlinarith only [hFn,hscl,hnon]

private theorem profile_saddle_gaussians (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x : Coordinate) (hxlo : position p i.val ≤ x.val) (hxhi : x.val ≤ 0) :
    Real.exp ((p.N:ℝ)*L p x.val) ≤ Real.exp (-(1/192:ℝ)*(x.val/w p)^2) ∧
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x.val) ≤
      Real.exp (-(1/192:ℝ)*(x.val/w p)^2) := by
  obtain ⟨hcentral,hhalf,hround,_⟩ := profile_saddle_geometry p hK i x hxlo hxhi
  have hL := limiting_rounded_saddle_positive p hK (-x.val) (neg_nonneg.mpr hxhi) hround
  have hpar : L p (-x.val) = L p x.val := primitive_even (beta p) x.val
  rw [hpar,neg_sq] at hL
  have hr := Real.sqrt_nonneg p.delta
  have hx3 : |x.val| ≤ 3*Real.sqrt p.delta := by linarith only [hcentral,hr]
  have hzero : CurieWeiss.thermodynamicSlope (beta p) 0 = 0 := by
    simp only [CurieWeiss.thermodynamicSlope,Real.artanh_zero,mul_zero,sub_self]
  have hQ := centered_limiting_phase_quartic p 0 x.val
    (by simpa only [abs_zero] using mul_nonneg (by norm_num : (0:ℝ)≤3) hr) hx3 hzero
  have hL0 : L p 0 = 0 := by simp [L]
  rw [hL0,CurieWeiss.entropyPotential_zero,sub_self,sub_zero,sub_zero] at hQ
  have habs4 : |x.val|^4 = x.val^4 := by
    calc
      _ = (|x.val|^2)^2 := by ring
      _ = (x.val^2)^2 := by rw [sq_abs]
      _ = x.val^4 := by ring
  rw [habs4] at hQ
  have hd2 : p.delta^2 ≤ (1/10000:ℝ) := by
    have hp := pow_le_pow_left₀ p.delta_pos.le p.delta_le 2
    norm_num at hp
    exact hp
  have hx2 : x.val^2 ≤ (1/4:ℝ) := by
    have hp := pow_le_pow_left₀ (abs_nonneg x.val) hhalf 2
    rw [sq_abs] at hp
    norm_num at hp
    exact hp
  have hprod := mul_le_mul hd2 hx2 (sq_nonneg x.val) (by norm_num : (0:ℝ)≤1/10000)
  have hcoef : 576*p.delta^2*x.val^2 ≤ (1/64:ℝ) := by nlinarith only [hprod]
  have herr := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg p.delta_pos.le (sq_nonneg x.val))
  have hF : CurieWeiss.entropyPotential (beta p) x.val ≤ -(p.delta/192)*x.val^2 := by
    have hdiff := (abs_le.mp hQ).1
    nlinarith only [hL,hdiff,herr]
  have hn : 0 ≤ (p.N:ℝ) := Nat.cast_nonneg p.N
  have hLn := mul_le_mul_of_nonneg_left hL hn
  have hFn := mul_le_mul_of_nonneg_left hF hn
  have hscl := profile_scaled_square p hK x.val
  constructor
  · apply Real.exp_le_exp.mpr
    have hnon : 0 ≤ (p.N:ℝ)*p.delta*x.val^2 :=
      mul_nonneg (mul_nonneg hn p.delta_pos.le) (sq_nonneg _)
    nlinarith only [hLn,hscl,hnon]
  · apply Real.exp_le_exp.mpr
    nlinarith only [hFn,hscl]

private theorem residual_amplitude_adjustment
    (B n δ u amp A e : ℝ)
    (hB : 0 ≤ B) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hamp : |amp - A| ≤ 1024 / n * (1 + δ * u ^ 2))
    (hA : |A| ≤ 2) (heB : |e| ≤ 2 * B)
    (he : |e| ≤ 300 / n * (1 + δ * u ^ 2)) :
    |amp * Real.exp e - A| ≤
      2048 * (Real.exp (2 * B) + 1) / n * (1 + u ^ 2) := by
  let T : ℝ := Real.exp (2 * B)
  let P : ℝ := 1 + u ^ 2
  have hT : 0 ≤ T := (Real.exp_pos _).le
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hpoly : 1 + δ * u ^ 2 ≤ P := by
    have h := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg u)
    dsimp only [P]
    linarith only [h]
  have hamp' : |amp - A| ≤ 1024 / n * P :=
    hamp.trans (mul_le_mul_of_nonneg_left hpoly (by positivity))
  have he' : |e| ≤ 300 / n * P :=
    he.trans (mul_le_mul_of_nonneg_left hpoly (by positivity))
  have heupper : e ≤ 2 * B := (le_abs_self e).trans heB
  have hexp : Real.exp e ≤ T := Real.exp_le_exp.mpr heupper
  have hshift : |Real.exp e - 1| ≤ (T + 1) * (300 / n * P) := by
    exact (shifted_exp_error_of_abs_le e (2 * B) heB).trans
      (mul_le_mul_of_nonneg_left he' (by positivity))
  have hfirst : |(amp - A) * Real.exp e| ≤ (1024 / n * P) * T := by
    rw [abs_mul, abs_of_pos (Real.exp_pos e)]
    exact mul_le_mul hamp' hexp (Real.exp_pos e).le (by positivity)
  have hsecond : |A * (Real.exp e - 1)| ≤ 2 * ((T + 1) * (300 / n * P)) := by
    rw [abs_mul]
    exact mul_le_mul hA hshift (abs_nonneg _) (by norm_num)
  have hsplit : amp * Real.exp e - A =
      (amp - A) * Real.exp e + A * (Real.exp e - 1) := by ring
  have hcoeff : (1024 * T + 600 * (T + 1)) / n ≤
      2048 * (T + 1) / n := by
    exact div_le_div_of_nonneg_right (by nlinarith only [hT]) hn.le
  calc
    _ = |(amp - A) * Real.exp e + A * (Real.exp e - 1)| := by rw [hsplit]
    _ ≤ |(amp - A) * Real.exp e| + |A * (Real.exp e - 1)| := abs_add_le _ _
    _ ≤ (1024 / n * P) * T + 2 * ((T + 1) * (300 / n * P)) :=
      add_le_add hfirst hsecond
    _ = ((1024 * T + 600 * (T + 1)) / n) * P := by ring
    _ ≤ (2048 * (T + 1) / n) * P := mul_le_mul_of_nonneg_right hcoeff hP
    _ = _ := rfl

private theorem profile_well_amplitude_bounds (x : ℝ) (hx : |x| ≤ 1/2) :
    |(Real.sqrt (1-x^2))⁻¹| ≤ 2 ∧
      |x/(Real.sqrt (1-x^2))^3| ≤ 8 ∧
      |(1+2*x^2)/(Real.sqrt (1-x^2))^5| ≤ 64 := by
  let R := Real.sqrt (1-x^2)
  have hx2 : x^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hrad : 0 < 1-x^2 := by linarith only [hx2]
  have hR : 0 < R := Real.sqrt_pos.mpr hrad
  have hR2 : R^2 = 1-x^2 := Real.sq_sqrt hrad.le
  have hRh : (1/2:ℝ) ≤ R := by nlinarith only [hR,hR2,hx2]
  have hR3 : (1/8:ℝ) ≤ R^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hRh 3
    norm_num at h
    exact h
  have hR5 : (1/32:ℝ) ≤ R^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hRh 5
    norm_num at h
    exact h
  change |R⁻¹| ≤ 2 ∧ |x/R^3| ≤ 8 ∧ |(1+2*x^2)/R^5| ≤ 64
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_pos (inv_pos.mpr hR), inv_eq_one_div]
    apply (div_le_iff₀ hR).2
    linarith only [hRh]
  · rw [abs_div,abs_of_pos (pow_pos hR 3)]
    apply (div_le_iff₀ (pow_pos hR 3)).2
    linarith only [hx,hR3]
  · rw [abs_div,abs_of_pos (pow_pos hR 5),
      abs_of_nonneg (by positivity : 0≤1+2*x^2)]
    apply (div_le_iff₀ (pow_pos hR 5)).2
    linarith only [hx2,hR5]

private theorem profile_saddle_amplitude_bounds (p : Parameters) (x : ℝ)
    (hxhalf : |x| ≤ 1/2) :
    |Real.cosh (beta p*x)| ≤ 2 ∧
      |beta p*Real.sinh (beta p*x)| ≤ 4 ∧
      |beta p^2*Real.cosh (beta p*x)| ≤ 8 := by
  have hb0 : 0 ≤ beta p := by dsimp only [beta]; linarith only [p.delta_pos]
  have hb2 : beta p ≤ 2 := by dsimp only [beta]; linarith only [p.delta_le]
  have hbx : |beta p*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hb0]
    have h := mul_le_mul hb2 hxhalf (abs_nonneg x) (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  obtain ⟨_,hcosh,hsinh⟩ := profile_cosh_quadratic_remainder (beta p*x) hbx
  have hH : |Real.cosh (beta p*x)| ≤ 2 := by
    rw [abs_of_pos (Real.cosh_pos _)]
    exact hcosh
  have hS : |Real.sinh (beta p*x)| ≤ 2 := hsinh.trans hcosh
  refine ⟨hH,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hb0]
    have h := mul_le_mul hb2 hS (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  · rw [abs_mul,abs_of_nonneg (sq_nonneg (beta p))]
    have hb4 : beta p^2 ≤ 4 := by
      have h := pow_le_pow_left₀ hb0 hb2 2
      norm_num at h
      exact h
    have h := mul_le_mul hb4 hH (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
    norm_num at h
    exact h

private theorem actual_well_derivative_cost (p : Parameters) (hK : 1 ≤ K p)
    (x : CurieWeiss.Hybrid.WellCoordinate p) :
    let g : ℝ → ℝ := fun y => (Real.sqrt (1-y^2))⁻¹ *
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) y-wellF p)))
    DifferentiableAt ℝ g x.val.val ∧
      DifferentiableAt ℝ (deriv g) x.val.val ∧
      w p^2*|deriv (deriv g) x.val.val| ≤
        12800*(1+((x.val.val+s p)/w p)^2)*
          Real.exp (-(1/192:ℝ)*((x.val.val+s p)/w p)^2) := by
  let z := x.val.val
  let n : ℝ := p.N
  let R := Real.sqrt (1-z^2)
  let f := CurieWeiss.thermodynamicSlope (beta p) z
  let fp := 1/(1-z^2)-beta p
  let E := Real.exp (-(n*(CurieWeiss.entropyPotential (beta p) z-wellF p)))
  let g : ℝ → ℝ := fun y => (Real.sqrt (1-y^2))⁻¹ *
    Real.exp (-(n*(CurieWeiss.entropyPotential (beta p) y-wellF p)))
  change DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (deriv g) z ∧ _
  obtain ⟨hc,hz,hneg,_⟩ := profile_well_geometry p x
  have hhalf : |z| ≤ 1/2 := (CurieWeiss.Hybrid.wellCoordinate_is_central p x).le
  have hxi := (central_three_derivative_bounds p z hz).1
  have hfp : |fp| ≤ 12*p.delta := (central_three_derivative_bounds p z hz).2
  have hf := central_three_lipschitz p (-s p) z hc hz
  have hzcenter : CurieWeiss.thermodynamicSlope (beta p) (-s p) = 0 :=
    centered_thermodynamicSlope_zero p (-s p) (Or.inl rfl)
  rw [hzcenter,sub_zero,sub_neg_eq_add] at hf
  obtain ⟨hA,hA1,hA2⟩ := profile_well_amplitude_bounds z hhalf
  have hD := uncut_well_profile_derivatives n (beta p) (wellF p) z hxi
  have hGauss : E ≤ Real.exp (-(1/192:ℝ)*((z+s p)/w p)^2) := by
    exact (profile_well_gaussians p hK x.val hneg.le).2
  have hwidth := profile_width_facts p hK
  have hcost := well_second_gaussian_cost n p.delta (w p) 64
    R⁻¹ (z/R^3) ((1+2*z^2)/R^5) f fp E (1/192) (z+s p)
    (Nat.cast_nonneg p.N) p.delta_pos.le hwidth.1 hwidth.2.2.2 hwidth.2.2.1
    (by norm_num) (hA.trans (by norm_num)) (hA1.trans (by norm_num)) hA2 hf hfp
    (Real.exp_pos _).le hGauss
  refine ⟨hD.1.differentiableAt,hD.2.differentiableAt,?_⟩
  rw [hD.2.deriv]
  convert hcost using 1 <;> norm_num [z]

private theorem actual_saddle_derivative_cost (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x : Coordinate)
    (hxlo : position p i.val ≤ x.val) (hxhi : x.val ≤ 0) :
    let g : ℝ → ℝ := fun y => Real.cosh (beta p*y)*
      Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) y)
    DifferentiableAt ℝ g x.val ∧ DifferentiableAt ℝ (deriv g) x.val ∧
      w p^2*|deriv (deriv g) x.val| ≤
        12800*(1+(x.val/w p)^2)*Real.exp (-(1/192:ℝ)*(x.val/w p)^2) := by
  let z := x.val
  let n : ℝ := p.N
  let b := beta p
  let H := Real.cosh (b*z)
  let S := Real.sinh (b*z)
  let f := CurieWeiss.thermodynamicSlope b z
  let fp := 1/(1-z^2)-b
  let E := Real.exp (n*CurieWeiss.entropyPotential b z)
  let g : ℝ → ℝ := fun y => Real.cosh (b*y)*
    Real.exp (n*CurieWeiss.entropyPotential b y)
  change DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (deriv g) z ∧ _
  obtain ⟨hz2,hhalf,_,_⟩ := profile_saddle_geometry p hK i x hxlo hxhi
  have hr := Real.sqrt_nonneg p.delta
  have hz3 : |z| ≤ 3*Real.sqrt p.delta := by linarith only [hz2,hr]
  have hxi := (central_three_derivative_bounds p z hz3).1
  have hfp : |fp| ≤ 12*p.delta := (central_three_derivative_bounds p z hz3).2
  have hzero : CurieWeiss.thermodynamicSlope b 0 = 0 := by
    simp only [CurieWeiss.thermodynamicSlope,Real.artanh_zero,mul_zero,sub_self]
  have hf := central_three_lipschitz p 0 z
    (by simpa only [abs_zero] using mul_nonneg (by norm_num : (0:ℝ)≤3) hr) hz3
  rw [hzero,sub_zero,sub_zero] at hf
  obtain ⟨hH,hS,hH2⟩ := profile_saddle_amplitude_bounds p z hhalf
  have hD := CurieWeiss.Physical.actual_saddle_profile_derivatives p z hxi
  have hGauss : E ≤ Real.exp (-(1/192:ℝ)*(z/w p)^2) :=
    (profile_saddle_gaussians p hK i x hxlo hxhi).2
  have hwidth := profile_width_facts p hK
  have hcost := well_second_gaussian_cost n p.delta (w p) 64 H (b*S) (b^2*H)
    (-f) (-fp) E (1/192) z
    (Nat.cast_nonneg p.N) p.delta_pos.le hwidth.1 hwidth.2.2.2 hwidth.2.2.1
    (by norm_num) (hH.trans (by norm_num)) (hS.trans (by norm_num))
    (hH2.trans (by norm_num)) (by simpa only [abs_neg] using hf)
    (by simpa only [abs_neg] using hfp) (Real.exp_pos _).le hGauss
  have hcoef :
      (b^2*H+2*b*n*S*f+n*H*fp+n^2*H*f^2)*E =
        (b^2*H-2*n*(b*S)*(-f)+H*(n^2*(-f)^2-n*(-fp)))*E := by ring
  refine ⟨hD.1.differentiableAt,hD.2.differentiableAt,?_⟩
  rw [hD.2.deriv]
  change w p^2*|(b^2*H+2*b*n*S*f+n*H*fp+n^2*H*f^2)*E| ≤ _
  rw [hcoef]
  convert hcost using 1 <;> norm_num [z]

private theorem profile_pair_budget (B n u : ℝ) (hB : 0 ≤ B) (hn : 0 < n)
    (z : ℝ)
    (hz : z ≤ (2 * (2048 * (Real.exp (2 * B) + 1)) + 2 * 2 * 576) / n *
      (1 + u ^ 4) * Real.exp (-(1 / 192 : ℝ) * u ^ 2)) :
    z ≤ 10000 * (Real.exp (2 * B) + 1) / n *
      (1 + u ^ 4) * Real.exp (-(1 / 192 : ℝ) * u ^ 2) := by
  have hc : 2 * (2048 * (Real.exp (2 * B) + 1)) + 2 * 2 * 576 ≤
      10000 * (Real.exp (2 * B) + 1) := by
    nlinarith only [(Real.exp_pos (2 * B)).le]
  exact hz.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hn.le) (by positivity))
    (Real.exp_pos _).le)

-- Conditional internal assembly: the uniform residual premise is produced from
-- the already sealed residual_uniform_bounds before p in the final result.
private theorem well_profile_error_of_residual_bound
    (B : ℝ) (hB : 0 ≤ B) (p : Parameters) (hK : 1 ≤ K p)
    (hres : ∀ y : Coordinate, |CurieWeiss.Hybrid.finiteResidual p y| ≤ B)
    (x : CurieWeiss.Hybrid.WellCoordinate p) :
    |CurieWeiss.Hybrid.wellDiffusion p x.val - CurieWeiss.Hybrid.wellReference p x| ≤
      10000 * (Real.exp (2 * B) + 1) / (p.N : ℝ) *
        (1 + ((x.val.val + s p) / w p) ^ 4) *
          Real.exp (-(1 / 192 : ℝ) * ((x.val.val + s p) / w p) ^ 2) := by
  let u := (x.val.val + s p) / w p
  let A : ℝ := (Real.sqrt (1 - x.val.val ^ 2))⁻¹
  let amp : ℝ := (a p x.val * H p x.val)⁻¹
  let e := CurieWeiss.Hybrid.finiteResidual p (wellCoordinate p) -
    CurieWeiss.Hybrid.finiteResidual p x.val
  let v := -((p.N : ℝ) * (L p x.val.val - L p (s p)))
  let r := -((p.N : ℝ) * (CurieWeiss.entropyPotential (beta p) x.val.val -
    CurieWeiss.entropyPotential (beta p) (s p)))
  have hn : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hxhalf : |x.val.val| ≤ 1 / 2 := (CurieWeiss.Hybrid.wellCoordinate_is_central p x).le
  have hA : |A| ≤ 2 := (profile_well_amplitude_bounds x.val.val hxhalf).1
  have hnrm := profile_well_normalized_bounds p hK x
  have hamp : |amp - A| ≤ 1024 / (p.N : ℝ) * (1 + p.delta * u ^ 2) := by
    have h := inverse_amplitude_full_well_window p hK x.val.val x.property
    change |amp - A| ≤ _ at h
    calc
      _ ≤ 1024 * (1 / (p.N : ℝ) + p.delta ^ 2 * |x.val.val + s p| ^ 2) := h
      _ = 1024 * (1 / (p.N : ℝ) + p.delta ^ 2 * (x.val.val + s p) ^ 2) := by rw [sq_abs]
      _ = _ := by rw [profile_quadratic_scale p hK]; dsimp only [u]; ring
  have heB : |e| ≤ 2 * B := by
    exact (abs_sub _ _).trans (by linarith only [hres (wellCoordinate p), hres x.val])
  have he : |e| ≤ 300 / (p.N : ℝ) * (1 + p.delta * u ^ 2) := by
    change |residualRaw p (s p) - residualRaw p x.val.val| ≤ _
    rw [abs_sub_comm]
    exact hnrm.2
  have hadjust := residual_amplitude_adjustment B (p.N : ℝ) p.delta u amp A e hB hn
    p.delta_pos.le (by linarith only [p.delta_le]) hamp hA heB he
  have hgauss := profile_well_gaussians p hK x.val (profile_well_geometry p x).2.2.1.le
  have hphase : |v - r| ≤ 576 / (p.N : ℝ) * u ^ 4 := by
    have heq : v - r = -(p.N : ℝ) *
        ((L p x.val.val - L p (s p)) -
          (CurieWeiss.entropyPotential (beta p) x.val.val -
            CurieWeiss.entropyPotential (beta p) (s p))) := by dsimp only [v, r]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hn]
    apply hnrm.1.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith only [p.delta_le] : 576 * p.delta ≤ 576) hn.le
  have hpair := profile_pair_gaussian_comparison (p.N : ℝ)
    (2048 * (Real.exp (2 * B) + 1)) 576 2 (1 / 192) u
    (amp * Real.exp e) A v r hn (by positivity) (by norm_num) (by norm_num)
    hadjust hA hgauss.1 hgauss.2 hphase
  rw [well_density_exact]
  change |(amp * Real.exp e) * Real.exp v - A * Real.exp r| ≤ _
  exact profile_pair_budget B (p.N : ℝ) u hB hn _ hpair

private theorem saddle_profile_error_of_residual_bound
    (B : ℝ) (hB : 0 ≤ B) (p : Parameters) (hK : 1 ≤ K p)
    (hres : ∀ y : Coordinate, |CurieWeiss.Hybrid.finiteResidual p y| ≤ B)
    (i : Initial p) (x : Coordinate) (hxlo : position p i.val ≤ x.val) (hxhi : x.val ≤ 0) :
    |CurieWeiss.Hybrid.saddleDiffusion p x - CurieWeiss.Hybrid.saddleReference p x| ≤
      10000 * (Real.exp (2 * B) + 1) / (p.N : ℝ) *
        (1 + (x.val / w p) ^ 4) * Real.exp (-(1 / 192 : ℝ) * (x.val / w p) ^ 2) := by
  let u := x.val / w p
  let A : ℝ := H p x
  let e := CurieWeiss.Hybrid.finiteResidual p x
  let v := (p.N : ℝ) * L p x.val
  let r := (p.N : ℝ) * CurieWeiss.entropyPotential (beta p) x.val
  have hn : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hxhalf := (profile_saddle_geometry p hK i x hxlo hxhi).2.1
  have hA : |A| ≤ 2 := (profile_saddle_amplitude_bounds p x.val hxhalf).1
  have hnrm := profile_saddle_normalized_bounds p hK i x hxlo hxhi
  have hamp : |A - A| ≤ 1024 / (p.N : ℝ) * (1 + p.delta * u ^ 2) := by
    rw [sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (by norm_num) hn.le)
      (by nlinarith only [mul_nonneg p.delta_pos.le (sq_nonneg u)])
  have heB : |e| ≤ 2 * B := (hres x).trans (by linarith only [hB])
  have he : |e| ≤ 300 / (p.N : ℝ) * (1 + p.delta * u ^ 2) := hnrm.2
  have hadjust := residual_amplitude_adjustment B (p.N : ℝ) p.delta u A A e hB hn
    p.delta_pos.le (by linarith only [p.delta_le]) hamp hA heB he
  have hgauss := profile_saddle_gaussians p hK i x hxlo hxhi
  have hphase : |v - r| ≤ 576 / (p.N : ℝ) * u ^ 4 := by
    have heq : v - r = (p.N : ℝ) *
        (L p x.val - CurieWeiss.entropyPotential (beta p) x.val) := by dsimp only [v, r]; ring
    rw [heq, abs_mul, abs_of_pos hn]
    apply hnrm.1.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith only [p.delta_le] : 576 * p.delta ≤ 576) hn.le
  have hpair := profile_pair_gaussian_comparison (p.N : ℝ)
    (2048 * (Real.exp (2 * B) + 1)) 576 2 (1 / 192) u
    (A * Real.exp e) A v r hn (by positivity) (by norm_num) (by norm_num)
    hadjust hA hgauss.1 hgauss.2 hphase
  rw [saddle_density_exact]
  change |(A * Real.exp e) * Real.exp v - A * Real.exp r| ≤ _
  exact profile_pair_budget B (p.N : ℝ) u hB hn _ hpair

public theorem result :
    ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
    ∀ (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      (∀ x : WellCoordinate p,
        |wellDiffusion p x.val - wellReference p x| ≤
          C / (p.N : ℝ) * (1 + ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 4) * Real.exp (-c * ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 2) ∧
        DifferentiableAt ℝ (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y - CurieWeiss.Physical.wellF p)))) x.val.val ∧
        DifferentiableAt ℝ (deriv (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y - CurieWeiss.Physical.wellF p))))) x.val.val ∧
        CurieWeiss.Physical.w p ^ 2 * |deriv (deriv (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y - CurieWeiss.Physical.wellF p))))) x.val.val| ≤
          C * (1 + ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 2) * Real.exp (-c * ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 2)) ∧
      (∀ x : CurieWeiss.Physical.Coordinate, CurieWeiss.Physical.position p i.val ≤ x.val ∧ x.val ≤ 0 →
        |saddleDiffusion p x - saddleReference p x| ≤
          C / (p.N : ℝ) * (1 + (x.val / CurieWeiss.Physical.w p) ^ 4) * Real.exp (-c * (x.val / CurieWeiss.Physical.w p) ^ 2) ∧
        DifferentiableAt ℝ (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p * y) * Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y)) x.val ∧
        DifferentiableAt ℝ (deriv (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p * y) * Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y))) x.val ∧
        CurieWeiss.Physical.w p ^ 2 * |deriv (deriv (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p * y) * Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y))) x.val| ≤
          C * (1 + (x.val / CurieWeiss.Physical.w p) ^ 2) * Real.exp (-c * (x.val / CurieWeiss.Physical.w p) ^ 2)) :=
by
  obtain ⟨B, K0, hB, hK0, hres⟩ := CurieWeiss.Hybrid.residual_uniform_bounds
  let C : ℝ := 20000 * (Real.exp (2 * B) + 1)
  have hCerr : 10000 * (Real.exp (2 * B) + 1) ≤ C := by
    dsimp only [C]
    nlinarith only [(Real.exp_pos (2 * B)).le]
  have hCcost : (12800 : ℝ) ≤ C := by
    have ht := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB.le)
    dsimp only [C]
    nlinarith only [ht]
  refine ⟨C, 1 / 192, K0, ?_, by norm_num, hK0, ?_⟩
  · dsimp only [C]
    positivity
  · intro p i hK
    have hK1 : 1 ≤ K p := hK0.trans hK
    have hbnd := (hres p hK).1
    have hn : 0 ≤ (p.N : ℝ) := Nat.cast_nonneg p.N
    constructor
    · intro x
      have he := well_profile_error_of_residual_bound B hB.le p hK1 hbnd x
      obtain ⟨hd1, hd2, hdd⟩ := actual_well_derivative_cost p hK1 x
      refine ⟨he.trans ?_, hd1, hd2, hdd.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCerr hn) (by positivity))
          (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCcost (by positivity)) (Real.exp_pos _).le
    · intro x hx
      have he := saddle_profile_error_of_residual_bound B hB.le p hK1 hbnd i x hx.1 hx.2
      obtain ⟨hd1, hd2, hdd⟩ := actual_saddle_derivative_cost p hK1 i x hx.1 hx.2
      refine ⟨he.trans ?_, hd1, hd2, hdd.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCerr hn) (by positivity))
          (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCcost (by positivity)) (Real.exp_pos _).le


-- Ordinary source-geometry exports for the subsequent Green comparison.
-- They expose approved coordinate objects, never the private raw primitive.
public theorem limiting_well_geometry (p : Parameters) (x : Coordinate) (hxhi : x.val ≤ 0) :
    (p.delta / 192) * (x.val + s p) ^ 2 ≤
      CurieWeiss.Hybrid.limitingPotential p x -
        CurieWeiss.Hybrid.limitingPotential p (wellCoordinate p) := by
  have hy : -x.val ∈ Icc (0 : ℝ) 1 :=
    ⟨neg_nonneg.mpr hxhi, by linarith only [x.property.1]⟩
  have h := limiting_gap_global_positive p (-x.val) hy
  have hp : L p (-x.val) = L p x.val := primitive_even (beta p) x.val
  rw [hp] at h
  change (p.delta / 192) * (x.val + s p) ^ 2 ≤ L p x.val - L p (s p)
  convert h using 1 <;> ring

public theorem limiting_saddle_geometry (p : Parameters) (hK : 1 ≤ K p)
    (i : Initial p) (x : Coordinate) (hxlo : position p i.val ≤ x.val) (hxhi : x.val ≤ 0) :
    CurieWeiss.Hybrid.limitingPotential p x ≤ -(p.delta / 48) * x.val ^ 2 := by
  have h := limiting_rounded_saddle_positive p hK (-x.val) (neg_nonneg.mpr hxhi)
    (profile_saddle_geometry p hK i x hxlo hxhi).2.2.1
  have hp : L p (-x.val) = L p x.val := primitive_even (beta p) x.val
  rw [hp, neg_sq] at h
  exact h

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.ActualProfilePair
