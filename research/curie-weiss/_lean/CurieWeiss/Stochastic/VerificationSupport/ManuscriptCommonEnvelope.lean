module

import all CurieWeiss.Stochastic.VerificationSupport.SourceCentralPhaseUpper
import all CurieWeiss.Hybrid.Provider.ActualProfilePair
import CurieWeiss.Canonical.Pilot.PhaseLocalization
import CurieWeiss.Canonical.Pilot.LocalizationGeometry

set_option autoImplicit false
open MeasureTheory Set
open CurieWeiss.Physical
open CurieWeiss.Hybrid.Provider.ActualProfilePair
noncomputable section
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch

                                                                          
                                                                                 
                                                                                   
                                                                               
private theorem actual_source_remote_limiting_gap (p : Parameters) (x : ℝ)
    (hxlo : -1≤x) (hxhi : x≤-(1/2:ℝ)) :
    (1/600:ℝ)≤
      (∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y)-
      (∫ y in (0:ℝ)..s p,CurieWeiss.reducedSlope (beta p) y) := by
  have hs := s_lt_quarter p
  have hm := limiting_monotone_above_s p
    (show (1/2:ℝ)∈Icc (s p) 1 from ⟨by linarith,by norm_num⟩)
    (show -x∈Icc (s p) 1 from ⟨by linarith,by linarith⟩)
    (show (1/2:ℝ)≤-x by linarith)
  change (∫ y in (0:ℝ)..(1/2:ℝ),CurieWeiss.reducedSlope (beta p) y)≤
    (∫ y in (0:ℝ)..(-x),CurieWeiss.reducedSlope (beta p) y) at hm
  rw [primitive_even (beta p) x] at hm
  have ht := limiting_gap_entropy_transfer p (1/2) (by constructor <;> norm_num)
  have he := entropy_remote_gap p (-(1/2:ℝ)) (by norm_num) (by norm_num)
  rw [CurieWeiss.entropyPotential_even] at he
  change (CurieWeiss.entropyPotential (beta p) (1/2)-
    CurieWeiss.entropyPotential (beta p) (s p))/2≤
    (∫ y in (0:ℝ)..(1/2:ℝ),CurieWeiss.reducedSlope (beta p) y)-
      (∫ y in (0:ℝ)..s p,CurieWeiss.reducedSlope (beta p) y) at ht
  change (1/300:ℝ)≤CurieWeiss.entropyPotential (beta p) (1/2)-
    CurieWeiss.entropyPotential (beta p) (s p) at he
  linarith

private theorem actual_source_window_phase_upper
    (p : Parameters) (hK : 1≤K p) (x : ℝ) (hx : |x+s p|≤w p) :
    CurieWeiss.entropyPotential (beta p) x-CurieWeiss.entropyPotential (beta p) (s p)≤12/(p.N:ℝ) ∧
    (∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y)-
      (∫ y in (0:ℝ)..s p,CurieWeiss.reducedSlope (beta p) y)≤12/(p.N:ℝ) := by
  have hn : (0:ℝ)<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hnd : 0<(p.N:ℝ)*p.delta := mul_pos hn p.delta_pos
  have hwfacts := profile_width_facts p hK
  have hw2 : w p^2≤p.delta := by
    rw [hwfacts.2.1]
    apply (div_le_iff₀ hnd).2
    have hk : 1≤(p.N:ℝ)*p.delta^2 := hK
    nlinarith only [hk]
  have hr : 0<Real.sqrt p.delta := Real.sqrt_pos.mpr p.delta_pos
  have hrsq := Real.sq_sqrt p.delta_pos.le
  have hw : w p≤Real.sqrt p.delta := by nlinarith only [hw2,hwfacts.1,hr,hrsq]
  have hs := localization_root_rounding_bounds p hK
  have hsp := (s_mem_Ioo p).1
  have ha : |-s p|≤3*Real.sqrt p.delta := by
    rw [abs_neg,abs_of_pos hsp]
    linarith only [hs.2.1,hr]
  have hb : |x|≤3*Real.sqrt p.delta := by
    have htri : |x|≤|x+s p|+s p := by
      have ht := abs_sub (x+s p) (s p)
      simpa only [add_sub_cancel_right,abs_of_pos hsp] using ht
    linarith only [htri,hx,hw,hs.2.1,hr]
  have hzero := centered_thermodynamicSlope_zero p (-s p) (Or.inl rfl)
  have hp := actual_source_central_phase_upper p (-s p) x ha hb hzero
  have hF := hp.1
  have hV := hp.2
  rw [CurieWeiss.entropyPotential_even,sub_neg_eq_add] at hF
  rw [primitive_even (beta p) (s p),sub_neg_eq_add] at hV
  have hsq : (x+s p)^2≤w p^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (x+s p)) hx 2
    simpa only [sq_abs] using h
  have hcost : 12*p.delta*w p^2=12/(p.N:ℝ) := by
    rw [hwfacts.2.1]
    field_simp [hn.ne',p.delta_pos.ne']
  have hbnd : 12*p.delta*(x+s p)^2≤12/(p.N:ℝ) := by
    calc
      _ ≤ 12*p.delta*w p^2 := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (by norm_num) p.delta_pos.le)
      _ = _ := hcost
  constructor
  · exact (le_abs_self _).trans (hF.trans hbnd)
  · exact (le_abs_self _).trans (hV.trans hbnd)

private theorem actual_source_rounded_phase_bounds
    (p : Parameters) (i : Initial p) (hK : 1≤K p) (x : ℝ)
    (hxlo : position p i.val≤x) (hxhi : x≤0) :
    ((p.delta/192)*x^2≤-CurieWeiss.entropyPotential (beta p) x ∧
      -CurieWeiss.entropyPotential (beta p) x≤12*p.delta*x^2) ∧
    ((p.delta/48)*x^2≤-(∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y) ∧
      -(∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y)≤12*p.delta*x^2) := by
  have hxl : -1≤x := (position_bounds p i.val).1.trans hxlo
  let X : Coordinate := ⟨x,hxl,hxhi.trans (by norm_num)⟩
  have hFg := (profile_saddle_gaussians p hK i X hxlo hxhi).2
  have hFexp := Real.exp_le_exp.mp hFg
  have hscale := profile_scaled_square p hK x
  have hn : (0:ℝ)<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hN : (p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x≤
      (p.N:ℝ)*(-(p.delta/192)*x^2) := by
    change (p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x≤-(1/192:ℝ)*(x/w p)^2 at hFexp
    nlinarith only [hFexp,hscale]
  have hFl : (p.delta/192)*x^2≤-CurieWeiss.entropyPotential (beta p) x := by
    have h := (mul_le_mul_iff_right₀ hn).mp hN
    linarith only [h]
  have hVl := limiting_saddle_geometry p hK i X hxlo hxhi
  change (∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y)≤-(p.delta/48)*x^2 at hVl
  have hxb := (initial_position_sqrt_bounds p hK i).1
  have hxabs : |x|≤2*Real.sqrt p.delta := by
    apply abs_le.mpr
    exact ⟨(abs_le.mp hxb).1.trans hxlo,hxhi.trans (by positivity)⟩
  have hx3 : |x|≤3*Real.sqrt p.delta := hxabs.trans (by nlinarith [Real.sqrt_nonneg p.delta])
  have hz : CurieWeiss.thermodynamicSlope (beta p) 0=0 := by
    simp only [CurieWeiss.thermodynamicSlope,Real.artanh_zero,mul_zero,sub_self]
  have hp := actual_source_central_phase_upper p 0 x
    (by simpa only [abs_zero] using
      (show (0:ℝ) ≤ 3*Real.sqrt p.delta by positivity)) hx3 hz
  have hFu : |CurieWeiss.entropyPotential (beta p) x|≤12*p.delta*x^2 := by
    simpa only [CurieWeiss.entropyPotential_zero,sub_zero] using hp.1
  have hVu : |∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y|≤12*p.delta*x^2 := by
    simpa only [intervalIntegral.integral_same,sub_zero] using hp.2
  exact ⟨⟨hFl,(neg_le_abs _).trans hFu⟩,⟨by linarith only [hVl],(neg_le_abs _).trans hVu⟩⟩

/-! Literal exact type from the source-assembly obligation packet. No wider
phase class, finite-N phase replacement, physical-window restriction, or hidden
lower-level estimate is introduced as a caller hypothesis. -/
private theorem actual_source_exact_common_envelopes :
    ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
      ∀ (p : CurieWeiss.Physical.Parameters)
        (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      ∀ Φ : ℝ → ℝ,
      (Φ = CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) ∨
        Φ = (fun x : ℝ => ∫ y in (0 : ℝ)..x,
          CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y)) →
      (∀ x : ℝ, -1 ≤ x → x ≤ 0 →
        c * p.delta * (x + CurieWeiss.Physical.s p) ^ 2 ≤
          Φ x - Φ (CurieWeiss.Physical.s p)) ∧
      (∀ x : ℝ, CurieWeiss.Physical.position p i.val ≤ x → x ≤ 0 →
        c * p.delta * x ^ 2 ≤ -Φ x ∧ -Φ x ≤ C * p.delta * x ^ 2) ∧
      (∀ x : ℝ, -1 ≤ x → x ≤ -(1 / 2 : ℝ) →
        c ≤ Φ x - Φ (CurieWeiss.Physical.s p)) ∧
      (∀ x : ℝ, |x + CurieWeiss.Physical.s p| ≤ CurieWeiss.Physical.w p →
        Φ x - Φ (CurieWeiss.Physical.s p) ≤ C / (p.N : ℝ)) := by
  refine ⟨12,1/600,1,by norm_num,by norm_num,by norm_num,?_⟩
  intro p i hK Φ hΦ
  rcases hΦ with rfl | rfl
  · refine ⟨?_,?_,?_,?_⟩
    · intro x hxlo hxhi
      have h := (entropy_phase_localization p x hxlo hxhi).2
      change (p.delta/6)*(x+s p)^2≤
        CurieWeiss.entropyPotential (beta p) x-CurieWeiss.entropyPotential (beta p) (s p) at h
      nlinarith only [h,mul_nonneg p.delta_pos.le (sq_nonneg (x+s p))]
    · intro x hxlo hxhi
      have h := (actual_source_rounded_phase_bounds p i hK x hxlo hxhi).1
      refine ⟨?_,h.2⟩
      nlinarith only [h.1,mul_nonneg p.delta_pos.le (sq_nonneg x)]
    · intro x hxlo hxhi
      have h := entropy_remote_gap p x hxlo (by linarith only [hxhi])
      change (1/300:ℝ)≤CurieWeiss.entropyPotential (beta p) x-
        CurieWeiss.entropyPotential (beta p) (s p) at h
      linarith only [h]
    · intro x hx
      exact (actual_source_window_phase_upper p hK x hx).1
  · refine ⟨?_,?_,?_,?_⟩
    · intro x hxlo hxhi
      let X : Coordinate := ⟨x,hxlo,hxhi.trans (by norm_num)⟩
      have h := limiting_well_geometry p X hxhi
      change (p.delta/192)*(x+s p)^2≤
        (∫ y in (0:ℝ)..x,CurieWeiss.reducedSlope (beta p) y)-
          (∫ y in (0:ℝ)..s p,CurieWeiss.reducedSlope (beta p) y) at h
      nlinarith only [h,mul_nonneg p.delta_pos.le (sq_nonneg (x+s p))]
    · intro x hxlo hxhi
      have h := (actual_source_rounded_phase_bounds p i hK x hxlo hxhi).2
      refine ⟨?_,h.2⟩
      nlinarith only [h.1,mul_nonneg p.delta_pos.le (sq_nonneg x)]
    · intro x hxlo hxhi
      exact actual_source_remote_limiting_gap p x hxlo hxhi
    · intro x hx
      exact (actual_source_window_phase_upper p hK x hx).2

end CurieWeiss.Stochastic.ReflectedDiffusionResearch
end
