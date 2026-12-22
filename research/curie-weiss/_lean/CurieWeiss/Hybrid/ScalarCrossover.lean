module

public import CurieWeiss.Canonical.Interface
import CurieWeiss.Hybrid.Frozen.JointGreenComparison
import CurieWeiss.AdjustedPhaseEstimate
import CurieWeiss.ConditionalCrossover

import CurieWeiss.Canonical.Pilot.PhaseLocalization
import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison

import CurieWeiss.Hybrid.Frozen.ResidualUniformBounds

open Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section
-- IMPLEMENTATION_BODY_BEGIN
open CurieWeiss.Physical

private theorem hybrid_coarse_green_q24 :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        |Real.log (GJ p i / GD p i) - (3 / 40 : ℝ) * L p| ≤
          C * (p.delta * L p + p.delta ^ 4 + 1 / K p) ∧
        p.delta ^ 4 / L p = 1 / ((p.N : ℝ) * p.delta) ∧
        1 / ((p.N : ℝ) * p.delta) = p.delta / K p := by
  obtain ⟨C, c, K0, hC, hc, hK0, hjoint⟩ := CurieWeiss.Hybrid.hybrid_joint_green_comparison
  let A : ℝ := C * (1 + 1 / c) + 47
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, K0, hA, hK0, ?_⟩
  intro p i hp
  have hn : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hδ : 0 < p.delta := p.delta_pos
  have hK : 0 < K p := by dsimp only [K]; positivity
  have hL : 0 < L p := by dsimp only [L]; positivity
  have hδ1 : p.delta ≤ 1 := p.delta_le.trans (by norm_num)
  have hδ2 : p.delta ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ p.delta_pos.le hδ1 2
  have hKn : K p ≤ (p.N : ℝ) := by
    simpa only [K, mul_one] using mul_le_mul_of_nonneg_left hδ2 hn.le
  have hinv : 1 / (p.N : ℝ) ≤ 1 / K p := one_div_le_one_div_of_le hK hKn
  have hexp : Real.exp (-c * K p) ≤ (1 / c) * (1 / K p) := by
    have hcK : 0 < c * K p := mul_pos hc hK
    have hle : c * K p ≤ Real.exp (c * K p) := by
      have h := Real.add_one_le_exp (c * K p)
      linarith only [h]
    have h := one_div_le_one_div_of_le hcK hle
    calc
      _ = 1 / Real.exp (c * K p) := by rw [neg_mul, Real.exp_neg, one_div]
      _ ≤ 1 / (c * K p) := h
      _ = (1 / c) * (1 / K p) := by rw [one_div_mul_one_div]
  have hb := (hjoint p i hp).2.2.1
  have hs : s p ∈ Ioo (0 : ℝ) 1 ∧ Real.artanh (s p) = (1 + p.delta) * s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1
  have hphase := CurieWeiss.adjusted_phase_uniform_leading p.N p.delta (s p)
    p.N_pos p.delta_pos p.delta_le hs.1 hs.2
  change |(p.N : ℝ) * (wellU p - wellF p) -
    (3 / 40 : ℝ) * (p.N : ℝ) * p.delta ^ 5| ≤
      42 * (p.N : ℝ) * p.delta ^ 6 + 4 * p.delta ^ 4 + 5 / (p.N : ℝ) at hphase
  have hphase' : |(p.N : ℝ) * (wellU p - wellF p) - (3 / 40 : ℝ) * L p| ≤
      42 * (p.delta * L p) + 4 * p.delta ^ 4 + 5 * (1 / K p) := by
    calc
      _ = |(p.N : ℝ) * (wellU p - wellF p) -
        (3 / 40 : ℝ) * (p.N : ℝ) * p.delta ^ 5| := by congr 1; dsimp only [L]; ring
      _ ≤ _ := hphase
      _ ≤ 42 * (p.delta * L p) + 4 * p.delta ^ 4 + 5 * (1 / K p) := by
        have he : 42 * (p.N : ℝ) * p.delta ^ 6 = 42 * (p.delta * L p) := by dsimp only [L]; ring
        have h5 : 5 / (p.N : ℝ) ≤ 5 * (1 / K p) := by
          simpa only [div_eq_mul_inv, one_div, one_mul] using
            mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 5)
        rw [he]
        exact add_le_add le_rfl h5
  have hcost : C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ≤
      (C * (1 + 1 / c)) * (1 / K p) := by
    calc
      _ ≤ C * (1 / K p + (1 / c) * (1 / K p)) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv hexp) hC.le
      _ = _ := by ring
  have hcoeff : 0 ≤ C * (1 + 1 / c) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ |Real.log (GJ p i / GD p i) - (p.N : ℝ) * (wellU p - wellF p)| +
          |(p.N : ℝ) * (wellU p - wellF p) - (3 / 40 : ℝ) * L p| := abs_sub_le _ _ _
      _ ≤ (C * (1 + 1 / c)) * (1 / K p) +
          (42 * (p.delta * L p) + 4 * p.delta ^ 4 + 5 * (1 / K p)) :=
        add_le_add (hb.trans hcost) hphase'
      _ ≤ A * (p.delta * L p + p.delta ^ 4 + 1 / K p) := by
        dsimp only [A]
        nlinarith only [mul_nonneg hcoeff (mul_pos p.delta_pos hL).le,
          mul_nonneg hcoeff (pow_nonneg p.delta_pos.le 4),
          mul_pos p.delta_pos hL, pow_nonneg p.delta_pos.le 4, one_div_pos.mpr hK]
  · dsimp only [L]
    field_simp [hn.ne', p.delta_pos.ne']
  · dsimp only [K]
    field_simp [hn.ne', p.delta_pos.ne']

private theorem hybrid_coarse_green_q25 :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      (∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        |Real.log (GJ p i / GD p i) / L p - (3 / 40 : ℝ)| ≤
          C * (p.delta + p.delta ^ 4 / L p + 1 / (K p * L p))) ∧
      ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ, Initial (p n)),
        Tendsto (fun n => (p n).delta) atTop (𝓝 (0 : ℝ)) →
        Tendsto (fun n => K (p n)) atTop atTop →
          (Tendsto (fun n => L (p n)) atTop (𝓝 (0 : ℝ)) →
            Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n))) atTop (𝓝 (0 : ℝ)) ∧
            Tendsto (fun n => GJ (p n) (i n) / GD (p n) (i n)) atTop (𝓝 (1 : ℝ))) ∧
          (∀ ell : ℝ, 0 < ell →
            Tendsto (fun n => L (p n)) atTop (𝓝 ell) →
              Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n))) atTop
                (𝓝 ((3 / 40 : ℝ) * ell)) ∧
              Tendsto (fun n => GJ (p n) (i n) / GD (p n) (i n)) atTop
                (𝓝 (Real.exp ((3 / 40 : ℝ) * ell)))) ∧
          (Tendsto (fun n => L (p n)) atTop atTop →
            Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n)) / L (p n)) atTop
              (𝓝 (3 / 40 : ℝ)) ∧
            Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n))) atTop atTop ∧
            Tendsto (fun n => GJ (p n) (i n) / GD (p n) (i n)) atTop atTop) := by
  obtain ⟨C, K0, hC, hK0, hquant⟩ := hybrid_coarse_green_q24
  obtain ⟨Cpos, cpos, Kpos, hCpos, hcpos, hKpos, hjoint⟩ :=
    CurieWeiss.Hybrid.hybrid_joint_green_comparison
  have hLpos (p : Parameters) : 0 < L p := by
    dsimp only [L]
    exact mul_pos (Nat.cast_pos.mpr p.N_pos) (pow_pos p.delta_pos 5)
  have hnormalized (p : Parameters) (i : Initial p) (hp : K0 ≤ K p) :
      |Real.log (GJ p i / GD p i) / L p - (3 / 40 : ℝ)| ≤
        C * (p.delta + p.delta ^ 4 / L p + 1 / (K p * L p)) := by
    have H := (hquant p i hp).1
    have hrewrite : Real.log (GJ p i / GD p i) / L p - (3 / 40 : ℝ) =
        (Real.log (GJ p i / GD p i) - (3 / 40 : ℝ) * L p) / L p := by
      rw [sub_div, mul_div_cancel_right₀ _ (hLpos p).ne']
    rw [hrewrite, abs_div, abs_of_pos (hLpos p)]
    calc
      _ ≤ (C * (p.delta * L p + p.delta ^ 4 + 1 / K p)) / L p :=
        div_le_div_of_nonneg_right H (hLpos p).le
      _ = _ := by
        rw [mul_div_assoc, add_div, add_div,
          mul_div_cancel_right₀ _ (hLpos p).ne', div_div]
  refine ⟨C, K0, hC, hK0, hnormalized, ?_⟩
  intro p i hdelta hK
  let R : ℕ → ℝ := fun n => GJ (p n) (i n) / GD (p n) (i n)
  let d : ℕ → ℝ := fun n => (p n).delta
  let k : ℕ → ℝ := fun n => K (p n)
  let l : ℕ → ℝ := fun n => L (p n)
  have hd : Tendsto d atTop (𝓝 (0 : ℝ)) := hdelta
  have hk : Tendsto k atTop atTop := hK
  have hregime : ∀ᶠ n in atTop, K0 ≤ K (p n) :=
    hK.eventually (eventually_ge_atTop K0)
  have hpositiveRegime : ∀ᶠ n in atTop, Kpos ≤ K (p n) :=
    hK.eventually (eventually_ge_atTop Kpos)
  have hR : ∀ᶠ n in atTop, 0 < R n := by
    filter_upwards [hpositiveRegime] with n hn
    have hpositive := hjoint (p n) (i n) hn
    exact div_pos hpositive.1 hpositive.2.1
  have hbound : ∀ᶠ n in atTop,
      |Real.log (R n) - (3 / 40 : ℝ) * l n| ≤
        C * (d n * l n + d n ^ 4 + 1 / k n) := by
    filter_upwards [hregime] with n hn
    exact (hquant (p n) (i n) hn).1
  have hinvK : Tendsto (fun n => 1 / k n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hk)
  have hfinite_log (ell : ℝ) (hl : Tendsto l atTop (𝓝 ell)) :
      Tendsto (fun n => Real.log (R n)) atTop (𝓝 ((3 / 40 : ℝ) * ell)) := by
    have hmajorant : Tendsto
        (fun n => C * (d n * l n + d n ^ 4 + 1 / k n)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (((hd.mul hl).add (hd.pow 4)).add hinvK).const_mul C
    have herr : Tendsto (fun n => Real.log (R n) - (3 / 40 : ℝ) * l n)
        atTop (𝓝 (0 : ℝ)) := by
      apply squeeze_zero_norm' _ hmajorant
      exact hbound.mono (fun n hn => by simpa only [Real.norm_eq_abs] using hn)
    simpa only [sub_add_cancel, zero_add] using herr.add (hl.const_mul (3 / 40 : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · intro hLzero
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero] using hfinite_log 0 hLzero
    · exact CurieWeiss.Conditional.crossover_zero R d k l C hd hk hLzero hR hbound
  · intro ell hell hLfinite
    exact ⟨hfinite_log ell hLfinite,
      CurieWeiss.Conditional.ratio_limit_of_uniform_log_error
        R d k l C ell hd hk hLfinite hR hbound⟩
  · intro hLinfty
    have hl : Tendsto l atTop atTop := hLinfty
    have hnormalized_event : ∀ᶠ n in atTop,
        |Real.log (R n) / l n - (3 / 40 : ℝ)| ≤
          C * (d n + d n ^ 4 / l n + 1 / (k n * l n)) := by
      filter_upwards [hregime] with n hn
      exact hnormalized (p n) (i n) hn
    have hquart_identity : ∀ᶠ n in atTop, d n ^ 4 / l n = d n / k n := by
      filter_upwards [hregime] with n hn
      exact (hquant (p n) (i n) hn).2.1.trans (hquant (p n) (i n) hn).2.2
    have hd_div_k : Tendsto (fun n => d n / k n) atTop (𝓝 (0 : ℝ)) := hd.div_atTop hk
    have hquart : Tendsto (fun n => d n ^ 4 / l n) atTop (𝓝 (0 : ℝ)) :=
      hd_div_k.congr' (hquart_identity.mono (fun n hn => hn.symm))
    have hinvL : Tendsto (fun n => 1 / l n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hl)
    have hinvKL : Tendsto (fun n => 1 / (k n * l n)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div_mul_one_div, zero_mul] using hinvK.mul hinvL
    have hmajorant : Tendsto
        (fun n => C * (d n + d n ^ 4 / l n + 1 / (k n * l n)))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_add, mul_zero] using ((hd.add hquart).add hinvKL).const_mul C
    have herr : Tendsto (fun n => Real.log (R n) / l n - (3 / 40 : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
      apply squeeze_zero_norm' _ hmajorant
      exact hnormalized_event.mono (fun n hn => by simpa only [Real.norm_eq_abs] using hn)
    have hNorm : Tendsto (fun n => Real.log (R n) / l n) atTop (𝓝 (3 / 40 : ℝ)) := by
      simpa only [sub_add_cancel, zero_add] using
        herr.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 / 40 : ℝ)) atTop (𝓝 (3 / 40 : ℝ)))
    have hcoeff : ∀ᶠ n in atTop, (3 / 80 : ℝ) ≤ Real.log (R n) / l n := by
      have H := hNorm.eventually (Ioi_mem_nhds (by norm_num : (3 / 80 : ℝ) < 3 / 40))
      exact H.mono (fun n hn => hn.le)
    have hlower : ∀ᶠ n in atTop, (3 / 80 : ℝ) * l n ≤ Real.log (R n) := by
      filter_upwards [hcoeff] with n hn
      exact (le_div_iff₀ (hLpos (p n))).1 hn
    have hlog : Tendsto (fun n => Real.log (R n)) atTop atTop :=
      tendsto_atTop_mono' atTop hlower (hl.const_mul_atTop (by norm_num))
    exact ⟨hNorm, hlog,
      CurieWeiss.Conditional.crossover_infinity R d k l C hd hk hl hR hbound⟩


private theorem hybrid_uniform_root_inversion :
    ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s →
      |s^2-3*δ+(27/5:ℝ)*δ^2|≤C*δ^3 := by
  refine ⟨100,by norm_num,?_⟩
  intro δ s hδ hδ0 hs hroot
  let u:ℝ:=s^2
  let r:ℝ:=δ-u/3-u^2/5
  have hu0:0≤u:=sq_nonneg s
  have hu:u≤3*δ:=(CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot).2
  have hsHalf:s≤1/2:=by
    have hsq:s^2≤3*δ:=hu
    nlinarith only [hsq,hδ0,hs.1]
  have hart:=CurieWeiss.artanh_fifth_order_bounds s hs.1.le hsHalf
  have hrmul:r*s=Real.artanh s-s-s^3/3-s^5/5:=by
    rw [hroot]
    dsimp only [r,u]
    ring
  have humul:((4/21:ℝ)*u^3)*s=(4/21:ℝ)*s^7:=by
    dsimp only [u]
    ring
  have hrmul0:0≤r*s:=by rw [hrmul];exact hart.1
  have hr0:0≤r:=by
    by_contra h
    have hh := mul_neg_of_neg_of_pos (lt_of_not_ge h) hs.1
    linarith only [hh,hrmul0]
  have hrmulupper:r*s≤((4/21:ℝ)*u^3)*s:=by
    rw [hrmul,humul]
    exact hart.2
  have hrupper:r≤(4/21:ℝ)*u^3:=by
    by_contra h
    have hh := mul_lt_mul_of_pos_right (lt_of_not_ge h) hs.1
    linarith only [hh,hrmulupper]
  have hbalance:δ=u/3+u^2/5+r:=by dsimp only [r];ring
  have hu2:u^2≤9*δ^2:=by
    have hp:=pow_le_pow_left₀ hu0 hu 2
    nlinarith only [hp]
  have hu3:u^3≤27*δ^3:=by
    have hp:=pow_le_pow_left₀ hu0 hu 3
    nlinarith only [hp]
  have hδ3:δ^3≤δ^2/100:=by
    have hm:=mul_le_mul_of_nonneg_right hδ0 (sq_nonneg δ)
    nlinarith only [hm]
  have hδ3non:0≤δ^3:=pow_nonneg hδ.le 3
  have hgap0:0≤3*δ-u:=sub_nonneg.mpr hu
  have hgap:3*δ-u≤8*δ^2:=by
    nlinarith only [hbalance,hrupper,hu2,hu3,hδ3,sq_nonneg δ]
  have hsum0:0≤3*δ+u:=by positivity
  have hsum:3*δ+u≤6*δ:=by linarith only [hu]
  have hprod:(3*δ-u)*(3*δ+u)≤48*δ^3:=by
    have hm:=mul_le_mul hgap hsum hsum0 (by positivity:0≤8*δ^2)
    nlinarith only [hm]
  have hprod0:0≤(3*δ-u)*(3*δ+u):=mul_nonneg hgap0 hsum0
  have hrthree:3*r≤16*δ^3:=by nlinarith only [hrupper,hu3,hδ3non]
  have hidentity:u-3*δ+(27/5:ℝ)*δ^2=
      (3/5:ℝ)*(3*δ-u)*(3*δ+u)-3*r:=by
    dsimp only [r]
    ring
  change |u-3*δ+(27/5:ℝ)*δ^2|≤100*δ^3
  rw [hidentity]
  apply abs_le.mpr
  constructor
  · nlinarith only [hprod0,hrthree,hδ3non]
  · nlinarith only [hprod,hr0,hδ3non]

-- Mathematical audit: the fifth-order remainder is divided ONLY by s>0.
-- u=s²≤3δ is the actual original root bound. r is derived inside the proof,
-- never an extra hypothesis. The preliminary 8δ² gap follows from δ≤.01.
-- No finite-N/Green/stochastic claim and no public scalar expansion is asserted.

private theorem hybrid_fixed_coordinate_phase_expansion :
    ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s → ∀ u∈Icc (0:ℝ) 1,
      |CurieWeiss.thermodynamicSlope (1+δ) (s*u)+
        s^3*(u*(1-u^2)/3)+s^5*(u*(1-u^4)/5)|≤C*s^7*u := by
  refine ⟨1/2,by norm_num,?_⟩
  intro δ s hδ hδ0 hs hroot u hu
  have hsUpper:s^2≤3*δ:=(CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot).2
  have hsHalf:s≤1/2:=by nlinarith only [hsUpper,hδ0,hs.1]
  have hsu0:0≤s*u:=mul_nonneg hs.1.le hu.1
  have hsu:s*u≤s:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hs.1.le
  let R:ℝ→ℝ:=fun x=>Real.artanh x-x-x^3/3-x^5/5
  have hRs:0≤R s ∧ R s≤(4/21:ℝ)*s^7:=
    CurieWeiss.artanh_fifth_order_bounds s hs.1.le hsHalf
  have hRsu:0≤R (s*u) ∧ R (s*u)≤(4/21:ℝ)*(s*u)^7:=
    CurieWeiss.artanh_fifth_order_bounds (s*u) hsu0 (hsu.trans hsHalf)
  have hu6:u^6≤1:=pow_le_one₀ hu.1 hu.2
  have hu7:u^7≤u:=by
    have hm:=mul_le_mul_of_nonneg_left hu6 hu.1
    nlinarith only [hm]
  have hRsuUpper:R (s*u)≤(4/21:ℝ)*s^7*u:=by
    calc
      _ ≤ (4/21:ℝ)*(s*u)^7:=hRsu.2
      _ = ((4/21:ℝ)*s^7)*u^7:=by rw [mul_pow];ring
      _ ≤ ((4/21:ℝ)*s^7)*u:=
        mul_le_mul_of_nonneg_left hu7 (mul_nonneg (by norm_num) (pow_nonneg hs.1.le 7))
  have huRs0:0≤u*R s:=mul_nonneg hu.1 hRs.1
  have huRsUpper:u*R s≤(4/21:ℝ)*s^7*u:=by
    have hm:=mul_le_mul_of_nonneg_left hRs.2 hu.1
    nlinarith only [hm]
  have hidentity:CurieWeiss.thermodynamicSlope (1+δ) (s*u)+
      s^3*(u*(1-u^2)/3)+s^5*(u*(1-u^4)/5)=R (s*u)-u*R s:=by
    dsimp only [CurieWeiss.thermodynamicSlope,R]
    rw [hroot]
    ring
  have hs7u:0≤s^7*u:=mul_nonneg (pow_nonneg hs.1.le 7) hu.1
  rw [hidentity]
  apply abs_le.mpr
  constructor
  · nlinarith only [hRsu.1,huRsUpper,hs7u]
  · nlinarith only [hRsuUpper,huRs0,hs7u]

-- Audit: the error is EXACTLY R(su)-uR(s), not two unrelated root premises.
-- Each term lies in [0,(4/21)s^7*u]; C=1/2 is a safe universal constant.
-- No division by u, so u=0 and u=1 are retained literally.
-- This is a phase expansion only; no integrated D or sharp delta coefficient
-- theorem is asserted or assumed, and no old comparison result is consumed.

open MeasureTheory

private theorem hybrid_B_density_polynomial_error (δ s x : ℝ)
    (hδ : 0<δ) (hδ0 : δ≤1/100) (hs : s∈Ioo (0:ℝ) 1)
    (hroot : Real.artanh s=(1+δ)*s) (hx : x∈Icc (0:ℝ) s) :
    |CurieWeiss.phaseResidualIntegrand (1+δ) x-
      x*CurieWeiss.physicalCubicProfile δ x^2|≤
      10*δ^3*x^3+(2/3:ℝ)*δ^4*x^5+2*δ*x^7 := by
  let r := CurieWeiss.negativePhaseProfile δ x
  let P := CurieWeiss.physicalCubicProfile δ x
  let t := CurieWeiss.localTanh (1+δ) x
  let z := CurieWeiss.reducedSlope (1+δ) x
  obtain ⟨hr0,hrP,hPA,hgap⟩ := CurieWeiss.profile_bounds δ s x hδ hδ0 hs hroot hx
  have hP0 : 0≤P := hr0.trans hrP
  have hrA : r≤δ*x := hrP.trans hPA
  have hAx : 0≤δ*x := mul_nonneg hδ.le hx.1
  have hs2 := (CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot).2
  have hx2 : x^2≤3*δ :=
    (pow_le_pow_left₀ hx.1 hx.2 2).trans hs2
  have hx3 : x^3≤3*δ*x := by
    have h := mul_le_mul_of_nonneg_right hx2 hx.1
    nlinarith only [h]
  have hβ0 : 0≤1+δ := by linarith only [hδ]
  have hβ2 : 1+δ≤2 := by linarith only [hδ0]
  have hβ3 : (1+δ)^3≤8 := by
    have h := pow_le_pow_left₀ hβ0 hβ2 3
    norm_num at h
    exact h
  have harg : 0≤(1+δ)*x := mul_nonneg hβ0 hx.1
  have htarg := CurieWeiss.tanh_le_self ((1+δ)*x) harg
  have htgap := CurieWeiss.sub_tanh_le_cubic ((1+δ)*x) harg
  have htargerr : |t-(1+δ)*x|≤8*δ*x := by
    rw [abs_of_nonpos (by exact sub_nonpos.mpr htarg)]
    have hcube := mul_le_mul_of_nonneg_right hβ3 (pow_nonneg hx.1 3)
    change - (Real.tanh ((1+δ)*x)-(1+δ)*x)≤_
    nlinarith only [htgap,hcube,hx3]
  have htminus : t-x=(t-(1+δ)*x)+δ*x := by ring
  have htclose : |t-x|≤10*δ*x := by
    rw [htminus]
    have h := (abs_add_le (t-(1+δ)*x) (δ*x)).trans
      (add_le_add htargerr le_rfl)
    rw [abs_of_nonneg hAx] at h
    nlinarith only [h,hAx]
  have hz2 : z^2≤(δ*x)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg z)
      (CurieWeiss.reducedSlope_profile_bound δ s x hδ hδ0 hs hroot hx).2 2
    simpa only [sq_abs] using h
  have hzsq : z^2=Real.tanh r^2 := by
    change CurieWeiss.reducedSlope (1+δ) x^2=Real.tanh (CurieWeiss.negativePhaseProfile δ x)^2
    rw [CurieWeiss.reducedSlope_root_interval δ s x hs hroot hx]
    ring
  have hrz0 : 0≤r^2-z^2 := by
    rw [hzsq]
    exact CurieWeiss.sq_sub_tanh_sq_nonneg r hr0
  have hrz : r^2-z^2≤(2/3:ℝ)*δ^4*x^4 := by
    rw [hzsq]
    calc
      _ ≤ (2/3:ℝ)*r^4 := CurieWeiss.sq_sub_tanh_sq_le_quartic r hr0
      _ ≤ (2/3:ℝ)*(δ*x)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0 hrA 4) (by norm_num)
      _ = _ := by ring
  have hPr0 : 0≤P^2-r^2 := sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrP 2)
  have hPr : P^2-r^2≤2*δ*x^6 := by
    have hsum : P+r≤2*δ*x := by linarith only [hPA,hrA]
    have heq : P^2-r^2=(P-r)*(P+r) := by ring
    rw [heq]
    have h := mul_le_mul hgap hsum (add_nonneg hP0 hr0) (pow_nonneg hx.1 5)
    exact h.trans_eq (by ring)
  have hterm1 : |(t-x)*z^2|≤10*δ^3*x^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg z)]
    have h := mul_le_mul htclose hz2 (sq_nonneg z) (mul_nonneg (mul_nonneg (by norm_num) hδ.le) hx.1)
    exact h.trans_eq (by ring)
  have hterm2 : |x*(z^2-r^2)|≤(2/3:ℝ)*δ^4*x^5 := by
    rw [abs_mul,abs_of_nonneg hx.1,abs_of_nonpos (by linarith only [hrz0] : z^2-r^2≤0)]
    have h := mul_le_mul_of_nonneg_left hrz hx.1
    convert h using 1 <;> ring
  have hterm3 : |x*(r^2-P^2)|≤2*δ*x^7 := by
    rw [abs_mul,abs_of_nonneg hx.1,abs_of_nonpos (by linarith only [hPr0] : r^2-P^2≤0)]
    have h := mul_le_mul_of_nonneg_left hPr hx.1
    convert h using 1 <;> ring
  have heq : t*z^2-x*P^2=(t-x)*z^2+x*(z^2-r^2)+x*(r^2-P^2) := by ring
  change |t*z^2-x*P^2|≤_
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hterm1 hterm2) hterm3)

private theorem hybrid_B_cubic_integral (δ s : ℝ) :
    (∫ x in (0:ℝ)..s,x*CurieWeiss.physicalCubicProfile δ x^2)=
      δ^2*s^4/4-δ*s^6/9+s^8/72 := by
  let Q : ℝ→ℝ := fun x=>δ^2*x^4/4-δ*x^6/9+x^8/72
  have hd (x : ℝ) : HasDerivAt Q (x*CurieWeiss.physicalCubicProfile δ x^2) x := by
    have d4 := (((hasDerivAt_id x).pow 4).const_mul (δ^2)).div_const 4
    have d6 := (((hasDerivAt_id x).pow 6).const_mul δ).div_const 9
    have d8 := ((hasDerivAt_id x).pow 8).div_const 72
    convert (d4.sub d6).add d8 using 1
    · funext y
      simp only [Q,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp only [CurieWeiss.physicalCubicProfile,id_eq]
      ring
  have hc : Continuous (fun x=>x*CurieWeiss.physicalCubicProfile δ x^2) := by
    unfold CurieWeiss.physicalCubicProfile
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hc.intervalIntegrable 0 s)]
  dsimp only [Q]
  norm_num

private theorem hybrid_B_integrated_cubic_error (δ s : ℝ)
    (hδ : 0<δ) (hδ0 : δ≤1/100) (hs : s∈Ioo (0:ℝ) 1)
    (hroot : Real.artanh s=(1+δ)*s) :
    |CurieWeiss.phaseResidual (1+δ) s-(δ^2*s^4/4-δ*s^6/9+s^8/72)|≤50*δ^5 := by
  let D := CurieWeiss.phaseResidualIntegrand (1+δ)
  let P : ℝ→ℝ := fun x=>x*CurieWeiss.physicalCubicProfile δ x^2
  let E : ℝ→ℝ := fun x=>D x-P x
  let B : ℝ→ℝ := fun x=>10*δ^3*x^3+(2/3:ℝ)*δ^4*x^5+2*δ*x^7
  have hsub : Icc (0:ℝ) s⊆Icc (-1:ℝ) 1 :=
    fun x hx=>⟨by linarith only [hx.1],hx.2.trans hs.2.le⟩
  have hD : ContinuousOn D (Icc (0:ℝ) s) :=
    (CurieWeiss.continuous_localTanh (1+δ)).continuousOn.mul
      (((CurieWeiss.continuousOn_reducedSlope (1+δ)).mono hsub).pow 2)
  have hP : Continuous P := by dsimp only [P,CurieWeiss.physicalCubicProfile]; fun_prop
  have hE : ContinuousOn E (Icc (0:ℝ) s) := hD.sub hP.continuousOn
  have hDI := hD.intervalIntegrable_of_Icc (μ:=volume) hs.1.le
  have hPI := hP.intervalIntegrable (μ:=volume) 0 s
  have hEI := hE.intervalIntegrable_of_Icc (μ:=volume) hs.1.le
  have hEabsI := hE.abs.intervalIntegrable_of_Icc (μ:=volume) hs.1.le
  have hBI : IntervalIntegrable B volume 0 s := (by fun_prop : Continuous B).intervalIntegrable 0 s
  have hEval : (∫ x in (0:ℝ)..s,E x)=CurieWeiss.phaseResidual (1+δ) s-
      (δ^2*s^4/4-δ*s^6/9+s^8/72) := by
    rw [intervalIntegral.integral_sub hDI hPI,hybrid_B_cubic_integral]
    rfl
  have hbound : |∫ x in (0:ℝ)..s,E x|≤∫ x in (0:ℝ)..s,B x := by
    exact (intervalIntegral.abs_integral_le_integral_abs hs.1.le).trans
      (intervalIntegral.integral_mono_on hs.1.le hEabsI hBI
        (fun x hx=>hybrid_B_density_polynomial_error δ s x hδ hδ0 hs hroot hx))
  have hBval : (∫ x in (0:ℝ)..s,B x)=
      (5/2:ℝ)*δ^3*s^4+(1/9:ℝ)*δ^4*s^6+(1/4:ℝ)*δ*s^8 := by
    let B1 : ℝ→ℝ := fun x=>10*δ^3*x^3
    let B2 : ℝ→ℝ := fun x=>(2/3:ℝ)*δ^4*x^5
    let B3 : ℝ→ℝ := fun x=>2*δ*x^7
    have h1 := (by fun_prop : Continuous B1).intervalIntegrable (μ:=volume) 0 s
    have h2 := (by fun_prop : Continuous B2).intervalIntegrable (μ:=volume) 0 s
    have h3 := (by fun_prop : Continuous B3).intervalIntegrable (μ:=volume) 0 s
    change (∫ x in (0:ℝ)..s,(B1 x+B2 x)+B3 x)=_
    rw [intervalIntegral.integral_add (h1.add h2) h3,intervalIntegral.integral_add h1 h2]
    dsimp only [B1,B2,B3]
    simp only [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  have hu := (CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot).2
  have hs4 : s^4≤9*δ^2 := by
    convert pow_le_pow_left₀ (sq_nonneg s) hu 2 using 1 <;> ring
  have hs6 : s^6≤27*δ^3 := by
    convert pow_le_pow_left₀ (sq_nonneg s) hu 3 using 1 <;> ring
  have hs8 : s^8≤81*δ^4 := by
    convert pow_le_pow_left₀ (sq_nonneg s) hu 4 using 1 <;> ring
  have hδ2 : δ^2≤1 := by
    have hd1 : δ≤1 := hδ0.trans (by norm_num : (1/100:ℝ)≤1)
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hd1)]
  have hδ7 : δ^7≤δ^5 := by
    have h := mul_le_mul_of_nonneg_left hδ2 (pow_nonneg hδ.le 5)
    convert h using 1 <;> ring
  have h4 := mul_le_mul_of_nonneg_left hs4 (by positivity : 0≤(5/2:ℝ)*δ^3)
  have h6 := mul_le_mul_of_nonneg_left hs6 (by positivity : 0≤(1/9:ℝ)*δ^4)
  have h8 := mul_le_mul_of_nonneg_left hs8 (by positivity : 0≤(1/4:ℝ)*δ)
  rw [hEval,hBval] at hbound
  nlinarith only [hbound,h4,h6,h8,hδ7,pow_nonneg hδ.le 5]

private theorem hybrid_B_polynomial_endpoint_defect (δ s : ℝ)
    (hδ : 0<δ) (hδ0 : δ≤1/100) (hs : s∈Ioo (0:ℝ) 1)
    (hroot : Real.artanh s=(1+δ)*s) :
    |(δ^2*s^4/4-δ*s^6/9+s^8/72)-(3/8:ℝ)*δ^4|≤41*δ^5 := by
  obtain ⟨hl,hu⟩ := CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot
  have hv0 : 0≤3*δ-s^2 := sub_nonneg.mpr hu
  have hv : 3*δ-s^2≤9*δ^2 := by
    have h := (div_le_iff₀ (by linarith only [hδ] : 0<1+3*δ)).mp hl
    have hh := mul_nonneg (by positivity : 0≤3*δ) (sub_nonneg.mpr hu)
    nlinarith only [h,hh]
  have hfac : (3/8:ℝ)*δ^4-(δ^2*s^4/4-δ*s^6/9+s^8/72)=
      (3*δ-s^2)^3*(s^2+δ)/72 := by ring
  have hfac0 : 0≤(3/8:ℝ)*δ^4-(δ^2*s^4/4-δ*s^6/9+s^8/72) := by
    rw [hfac]
    positivity
  have hpow := pow_le_pow_left₀ hv0 hv 3
  have hsum : s^2+δ≤4*δ := by linarith only [hu]
  have hprod := mul_le_mul hpow hsum (by positivity : 0≤s^2+δ)
    (pow_nonneg (by positivity : 0≤9*δ^2) 3)
  have hδ2 : δ^2≤1 := by
    have hd1 : δ≤1 := hδ0.trans (by norm_num : (1/100:ℝ)≤1)
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hd1)]
  have hδ7 : δ^7≤δ^5 := by
    have h := mul_le_mul_of_nonneg_left hδ2 (pow_nonneg hδ.le 5)
    convert h using 1 <;> ring
  rw [abs_of_nonpos (by linarith only [hfac0])]
  have hdef : (3/8:ℝ)*δ^4-(δ^2*s^4/4-δ*s^6/9+s^8/72)≤(81/2:ℝ)*δ^7 := by
    rw [hfac]
    exact (div_le_div_of_nonneg_right hprod (by norm_num : (0:ℝ)≤72)).trans_eq (by ring)
  nlinarith only [hdef,hδ7,pow_nonneg hδ.le 5]

private theorem hybrid_phase_residual_uniform_leading :
    ∃ C : ℝ,0<C ∧ ∀ (δ s : ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s →
      |CurieWeiss.phaseResidual (1+δ) s-(3/8:ℝ)*δ^4|≤C*δ^5 := by
  refine ⟨100,by norm_num,?_⟩
  intro δ s hδ hδ0 hs hroot
  have h1 := hybrid_B_integrated_cubic_error δ s hδ hδ0 hs hroot
  have h2 := hybrid_B_polynomial_endpoint_defect δ s hδ hδ0 hs hroot
  have h := (abs_sub_le (CurieWeiss.phaseResidual (1+δ) s)
    (δ^2*s^4/4-δ*s^6/9+s^8/72) ((3/8:ℝ)*δ^4)).trans (add_le_add h1 h2)
  nlinarith only [h,pow_nonneg hδ.le 5]

private theorem barrier_unit_polynomial_one :
    (∫ u in (0:ℝ)..1,(u*(1-u^2)/3)^3/3)=(1/3240:ℝ) := by
  let P:ℝ→ℝ:=fun u=>u^4/324-u^6/162+u^8/216-u^10/810
  have hd(u:ℝ):HasDerivAt P ((u*(1-u^2)/3)^3/3) u:=by
    have h:=((((hasDerivAt_id u).pow 4).div_const 324).sub
      (((hasDerivAt_id u).pow 6).div_const 162)).add
      (((hasDerivAt_id u).pow 8).div_const 216)
    have hh:=h.sub (((hasDerivAt_id u).pow 10).div_const 810)
    convert hh using 1
    · funext y
      simp only [P,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp only [id_eq]
      ring
  have hi:IntervalIntegrable (fun u:ℝ=>(u*(1-u^2)/3)^3/3) volume 0 1:=
    (by fun_prop:Continuous (fun u:ℝ=>(u*(1-u^2)/3)^3/3)).intervalIntegrable _ _
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hd u) hi
  calc
    _ = P 1-P 0 := h
    _ = _ := by norm_num [P]

private theorem barrier_unit_polynomial_two :
    (∫ u in (0:ℝ)..1,(u*(1-u^2)/3)^2*(u*(1-u^4)/5))=(1/1350:ℝ) := by
  let P:ℝ→ℝ:=fun u=>u^4/180-u^6/135+u^10/225-u^12/540
  have hd(u:ℝ):HasDerivAt P ((u*(1-u^2)/3)^2*(u*(1-u^4)/5)) u:=by
    have h:=((((hasDerivAt_id u).pow 4).div_const 180).sub
      (((hasDerivAt_id u).pow 6).div_const 135)).add
      (((hasDerivAt_id u).pow 10).div_const 225)
    have hh:=h.sub (((hasDerivAt_id u).pow 12).div_const 540)
    convert hh using 1
    · funext y
      simp only [P,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp only [id_eq]
      ring
  have hi:IntervalIntegrable (fun u:ℝ=>(u*(1-u^2)/3)^2*(u*(1-u^4)/5)) volume 0 1:=
    (by fun_prop:Continuous (fun u:ℝ=>(u*(1-u^2)/3)^2*(u*(1-u^4)/5))).intervalIntegrable _ _
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hd u) hi
  calc
    _ = P 1-P 0 := h
    _ = _ := by norm_num [P]

private theorem nonnegative_cube_perturbation (h q T e:ℝ)
    (hh0:0≤h)(hq0:0≤q)(hh:h≤T)(hq:q≤T)(he0:0≤e)(he:|h-q|≤e) :
    |h^3-q^3|≤3*e*T^2 := by
  have hT:0≤T:=hh0.trans hh
  have hh2:h^2≤T^2:=pow_le_pow_left₀ hh0 hh 2
  have hq2:q^2≤T^2:=pow_le_pow_left₀ hq0 hq 2
  have hhq:h*q≤T^2:=by
    have hm:=mul_le_mul hh hq hq0 hT
    nlinarith only [hm]
  have hf0:0≤h^2+h*q+q^2:=by positivity
  have hf:h^2+h*q+q^2≤3*T^2:=by linarith only [hh2,hq2,hhq]
  calc
    _ = |(h-q)*(h^2+h*q+q^2)|:=by congr 1;ring
    _ = |h-q| *(h^2+h*q+q^2):=by rw [abs_mul,abs_of_nonneg hf0]
    _ ≤ e*(3*T^2):=mul_le_mul he hf hf0 he0
    _ = _:=by ring

private theorem hybrid_limiting_barrier_in_s :
    ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s →
      |CurieWeiss.limitingBarrierDifference (1+δ) s-s^10/3240-s^12/1350|≤C*s^14 := by
  obtain ⟨Cf,hCf,hfixed⟩:=hybrid_fixed_coordinate_phase_expansion
  refine ⟨Cf+5,by positivity,?_⟩
  intro δ s hδ hδ0 hs hroot
  let p:ℝ→ℝ:=fun u=>u*(1-u^2)/3
  let q:ℝ→ℝ:=fun u=>u*(1-u^4)/5
  let f:ℝ→ℝ:=fun u=>CurieWeiss.limitingBarrierIntegrand (1+δ) (s*u)
  let m:ℝ→ℝ:=fun u=>s^9*p u^3/3+s^11*p u^2*q u
  have hsb:=CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot
  have hsHalf:s≤1/2:=by nlinarith only [hsb.2,hδ0,hs.1]
  have hs2:s^2≤1:=by nlinarith only [hsHalf,hs.1]
  have hδsmall:=mul_le_mul_of_nonneg_left hδ0 hδ.le
  have hδs:2*δ≤s^2:=by
    have hcomp:2*δ≤3*δ/(1+3*δ):=by
      apply (le_div_iff₀ (by linarith only [hδ]:0<1+3*δ)).2
      nlinarith only [hδsmall,hδ]
    exact hcomp.trans hsb.1
  have hs5:s^5≤s^3:=by
    calc
      _ = s^3*s^2:=by ring
      _ ≤ s^3*1:=mul_le_mul_of_nonneg_left hs2 (pow_nonneg hs.1.le 3)
      _ = _:=mul_one _
  have hs15:s^15≤s^13:=by
    calc
      _ = s^13*s^2:=by ring
      _ ≤ s^13*1:=mul_le_mul_of_nonneg_left hs2 (pow_nonneg hs.1.le 13)
      _ = _:=mul_one _
  have hpoint(u:ℝ)(hu:u∈Icc (0:ℝ) 1):|f u-m u|≤(Cf+5)*s^13:=by
    let h:ℝ:= -CurieWeiss.thermodynamicSlope (1+δ) (s*u)
    let A:ℝ:=s^3*p u
    let B:ℝ:=s^5*q u
    let Q:ℝ:=A+B
    have hsu0:0≤s*u:=mul_nonneg hs.1.le hu.1
    have hsu:s*u≤s:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hs.1.le
    have hprofile:=CurieWeiss.profile_bounds δ s (s*u) hδ hδ0 hs hroot ⟨hsu0,hsu⟩
    have hh0:0≤h:=hprofile.1
    have hhd:h≤δ*(s*u):=hprofile.2.1.trans hprofile.2.2.1
    have hh:h≤s^3:=by
      have hmul:=mul_le_mul_of_nonneg_left hδs hs.1.le
      have huMul:=mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hδ.le hs.1.le)
      nlinarith only [hhd,hmul,huMul,pow_nonneg hs.1.le 3]
    have hu2:u^2≤1:=pow_le_one₀ hu.1 hu.2
    have hu4:u^4≤1:=pow_le_one₀ hu.1 hu.2
    have hp0:0≤p u:=by
      exact div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu2)) (by norm_num)
    have hq0:0≤q u:=by
      exact div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu4)) (by norm_num)
    have hp:p u≤1/3:=by
      have hm:=mul_le_mul hu.2 (show 1-u^2≤1 by nlinarith only [sq_nonneg u])
        (sub_nonneg.mpr hu2) zero_le_one
      dsimp only [p]
      nlinarith only [hm]
    have hq:q u≤1/5:=by
      have hm:=mul_le_mul hu.2 (show 1-u^4≤1 by nlinarith only [pow_nonneg hu.1 4])
        (sub_nonneg.mpr hu4) zero_le_one
      dsimp only [q]
      nlinarith only [hm]
    have hA0:0≤A:=mul_nonneg (pow_nonneg hs.1.le 3) hp0
    have hB0:0≤B:=mul_nonneg (pow_nonneg hs.1.le 5) hq0
    have hAa:A≤s^3/3:=by
      have hm:=mul_le_mul_of_nonneg_left hp (pow_nonneg hs.1.le 3)
      change s^3*p u≤s^3/3
      nlinarith only [hm]
    have hBb:B≤s^5/5:=by
      have hm:=mul_le_mul_of_nonneg_left hq (pow_nonneg hs.1.le 5)
      change s^5*q u≤s^5/5
      nlinarith only [hm]
    have hQ0:0≤Q:=add_nonneg hA0 hB0
    have hQ:Q≤s^3:=by dsimp only [Q];nlinarith only [hAa,hBb,hs5,pow_nonneg hs.1.le 3]
    have hA:A≤s^3:=by nlinarith only [hAa,pow_nonneg hs.1.le 3]
    have hB:B≤s^5:=by nlinarith only [hBb,pow_nonneg hs.1.le 5]
    have hphase:=hfixed δ s hδ hδ0 hs hroot u hu
    have hgap:|h-Q|≤Cf*s^7:=by
      have heq:h-Q= -(CurieWeiss.thermodynamicSlope (1+δ) (s*u)+
        s^3*(u*(1-u^2)/3)+s^5*(u*(1-u^4)/5)):=by dsimp only [h,Q,A,B,p,q];ring
      rw [heq,abs_neg]
      exact hphase.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hCf.le (pow_nonneg hs.1.le 7)))
    have hcube:=nonnegative_cube_perturbation h Q (s^3) (Cf*s^7)
      hh0 hQ0 hh hQ (mul_nonneg hCf.le (pow_nonneg hs.1.le 7)) hgap
    have hcube':|h^3/3-Q^3/3|≤Cf*s^13:=by
      rw [←sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ)<3)]
      calc
        _ ≤ (3*(Cf*s^7)*(s^3)^2)/3:=div_le_div_of_nonneg_right hcube (by norm_num)
        _ = _:=by ring
    have hB2:B^2≤s^10:=by
      have hp:=pow_le_pow_left₀ hB0 hB 2
      nlinarith only [hp]
    have hAB2:A*B^2≤s^13:=by
      have hm:=mul_le_mul hA hB2 (sq_nonneg B) (pow_nonneg hs.1.le 3)
      nlinarith only [hm]
    have hB3:B^3≤s^15:=by
      have hp:=pow_le_pow_left₀ hB0 hB 3
      nlinarith only [hp]
    have hmodel:|Q^3/3-(A^3/3+A^2*B)|≤4*s^13:=by
      have heq:Q^3/3-(A^3/3+A^2*B)=A*B^2+B^3/3:=by dsimp only [Q];ring
      rw [heq,abs_of_nonneg (by positivity)]
      nlinarith only [hAB2,hB3,hs15,pow_nonneg hs.1.le 13]
    have ht:=CurieWeiss.tanh_cubic_remainder_bounds h hh0
    have hh5:h^5≤s^15:=by
      have hp:=pow_le_pow_left₀ hh0 hh 5
      nlinarith only [hp]
    have htanh:|h-Real.tanh h-h^3/3|≤s^13:=by
      rw [abs_of_nonpos (by linarith only [ht.1])]
      nlinarith only [ht.2,hh5,hs15,pow_nonneg hs.1.le 13]
    have htri1:=abs_sub_le (h-Real.tanh h) (h^3/3) (A^3/3+A^2*B)
    have htri2:=abs_sub_le (h^3/3) (Q^3/3) (A^3/3+A^2*B)
    have hpoly:m u=A^3/3+A^2*B:=by dsimp only [m,A,B];ring
    change |(h-Real.tanh h)-m u|≤_
    rw [hpoly]
    nlinarith only [htri1,htri2,htanh,hcube',hmodel]
  have hmap:MapsTo (fun u:ℝ=>s*u) (Icc (0:ℝ) 1) (Ioo (-1:ℝ) 1):=by
    intro u hu
    have h0:=mul_nonneg hs.1.le hu.1
    have h1:=mul_le_mul_of_nonneg_left hu.2 hs.1.le
    constructor <;>nlinarith only [h0,h1,hs.2]
  have hcphase:ContinuousOn (fun u:ℝ=>CurieWeiss.thermodynamicSlope (1+δ) (s*u)) (Icc (0:ℝ) 1):=
    (CurieWeiss.continuousOn_thermodynamicSlope (1+δ)).comp
      (continuous_const.mul continuous_id).continuousOn hmap
  have hcf:ContinuousOn f (Icc (0:ℝ) 1):=
    hcphase.neg.sub (CurieWeiss.continuous_tanh_exact.comp_continuousOn hcphase.neg)
  have hcm:Continuous m:=by dsimp only [m,p,q];fun_prop
  have hif:IntervalIntegrable f volume 0 1:=hcf.intervalIntegrable_of_Icc (by norm_num)
  have him:IntervalIntegrable m volume 0 1:=hcm.intervalIntegrable _ _
  have hp1:Continuous (fun u:ℝ=>p u^3/3):=by dsimp only [p];fun_prop
  have hp2:Continuous (fun u:ℝ=>p u^2*q u):=by dsimp only [p,q];fun_prop
  have hmfun:m=(fun u=>s^9*(p u^3/3)+s^11*(p u^2*q u)):=by funext u;dsimp only [m];ring
  have hmint:(∫ u in (0:ℝ)..1,m u)=s^9*(1/3240:ℝ)+s^11*(1/1350:ℝ):=by
    rw [hmfun,intervalIntegral.integral_add
      ((hp1.intervalIntegrable 0 1).const_mul (s^9)) ((hp2.intervalIntegrable 0 1).const_mul (s^11)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      barrier_unit_polynomial_one,barrier_unit_polynomial_two]
  have hbound:|(∫ u in (0:ℝ)..1,f u)-(s^9*(1/3240:ℝ)+s^11*(1/1350:ℝ))|≤(Cf+5)*s^13:=by
    have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun u=>f u-m u) (a:=(0:ℝ)) (b:=1) (C:=(Cf+5)*s^13)
      (fun u hu=>by
        have hu':u∈Icc (0:ℝ) 1:=by
          simpa only [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using uIoc_subset_uIcc hu
        simpa only [Real.norm_eq_abs] using hpoint u hu')
    rw [intervalIntegral.integral_sub hif him,hmint] at hb
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hb
  have hD:CurieWeiss.limitingBarrierDifference (1+δ) s=s*(∫ u in (0:ℝ)..1,f u):=by
    simpa only [CurieWeiss.limitingBarrierDifference,f,smul_eq_mul,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left
        (f:=CurieWeiss.limitingBarrierIntegrand (1+δ)) (a:=(0:ℝ)) (b:=1) s).symm
  have hidentity:CurieWeiss.limitingBarrierDifference (1+δ) s-s^10/3240-s^12/1350=
      s*((∫ u in (0:ℝ)..1,f u)-(s^9*(1/3240:ℝ)+s^11*(1/1350:ℝ))):=by rw [hD];ring
  rw [hidentity,abs_mul,abs_of_pos hs.1]
  calc
    _ ≤ s*((Cf+5)*s^13):=mul_le_mul_of_nonneg_left hbound hs.1.le
    _ = _:=by ring

-- Mathematical scope: actual D integral and x=s*u dilation proved explicitly.
-- Exact unit polynomial constants1/3240 and1/1350 are computed above.
-- Cf is opaque throughout. No value1/2 is assumed or unfolded.
-- O(s^14) only: this does NOT assert the later sharp delta expansion.

private theorem hybrid_limiting_barrier_delta_two_terms :
    ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s →
      |CurieWeiss.limitingBarrierDifference (1+δ) s-(3/40:ℝ)*δ^5+(27/200:ℝ)*δ^6|≤C*δ^7 := by
  obtain ⟨Cs,hCs,hbarrier⟩:=hybrid_limiting_barrier_in_s
  obtain ⟨Cr,hCr,hrootInverse⟩:=hybrid_uniform_root_inversion
  refine ⟨100000*(Cs+Cr+1),by positivity,?_⟩
  intro δ s hδ hδ0 hs hroot
  let u:ℝ:=s^2
  let v:ℝ:=3*δ
  let D:ℝ:=CurieWeiss.limitingBarrierDifference (1+δ) s
  have hu0:0≤u:=sq_nonneg s
  have hv0:0≤v:=by dsimp only [v];positivity
  have hb:=CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot
  have huv:u≤v:=hb.2
  have hden:0<1+3*δ:=by linarith only [hδ]
  have hlow:3*δ≤u*(1+3*δ):=(div_le_iff₀ hden).mp hb.1
  have hmul:=mul_le_mul_of_nonneg_left huv (by positivity:0≤3*δ)
  have hgap:|u-v|≤9*δ^2:=by
    rw [abs_of_nonpos (sub_nonpos.mpr huv),neg_sub]
    dsimp only [v] at *
    nlinarith only [hlow,hmul]
  have hrootErr:|u-v+(27/5:ℝ)*δ^2|≤Cr*δ^3:=hrootInverse δ s hδ hδ0 hs hroot
  have hu2:u^2≤9*δ^2:=by
    have hp:=pow_le_pow_left₀ hu0 huv 2
    dsimp only [v] at hp
    nlinarith only [hp]
  have hu3:u^3≤27*δ^3:=by
    have hp:=pow_le_pow_left₀ hu0 huv 3
    dsimp only [v] at hp
    nlinarith only [hp]
  have huv2:u^2*v≤27*δ^3:=by
    have hm:=mul_le_mul_of_nonneg_right hu2 hv0
    dsimp only [v] at hm
    nlinarith only [hm]
  have huvSq:u*v^2≤27*δ^3:=by
    have hm:=mul_le_mul_of_nonneg_right huv (sq_nonneg v)
    dsimp only [v] at hm
    nlinarith only [hm]
  let P:ℝ:=u^3+2*u^2*v+3*u*v^2+4*v^3
  have hP0:0≤P:=by dsimp only [P];positivity
  have hv3:v^3=27*δ^3:=by dsimp only [v];ring
  have hP:P≤270*δ^3:=by
    dsimp only [P]
    nlinarith only [hu3,huv2,huvSq,hv3]
  have hgapSq:(u-v)^2≤81*δ^4:=by
    have hp:=pow_le_pow_left₀ (abs_nonneg (u-v)) hgap 2
    rw [sq_abs] at hp
    nlinarith only [hp]
  have hquinticIdentity:u^5-v^5-5*v^4*(u-v)=(u-v)^2*P:=by dsimp only [P];ring
  have hquinticRemainder:|u^5-v^5-5*v^4*(u-v)|≤21870*δ^7:=by
    rw [hquinticIdentity,abs_of_nonneg (mul_nonneg (sq_nonneg _) hP0)]
    have hm:=mul_le_mul hgapSq hP hP0 (by positivity:0≤81*δ^4)
    nlinarith only [hm]
  have hrootLinear:|5*v^4*(u-v+(27/5:ℝ)*δ^2)|≤405*Cr*δ^7:=by
    rw [abs_mul,abs_of_nonneg (by positivity:0≤5*v^4)]
    calc
      _ ≤ (5*v^4)*(Cr*δ^3):=mul_le_mul_of_nonneg_left hrootErr (by positivity)
      _ = _:=by dsimp only [v];ring
  have hquintic:|u^5-(243*δ^5-2187*δ^6)|≤(21870+405*Cr)*δ^7:=by
    have heq:u^5-(243*δ^5-2187*δ^6)=
        (u^5-v^5-5*v^4*(u-v))+5*v^4*(u-v+(27/5:ℝ)*δ^2):=by dsimp only [v];ring
    rw [heq]
    exact (abs_add_le _ _).trans (by
      have h:=add_le_add hquinticRemainder hrootLinear
      convert h using 1 <;>ring)
  have hmon(j:ℕ)(hj:j≤5):u^j*v^(5-j)≤v^5:=by
    have hp:=pow_le_pow_left₀ hu0 huv j
    calc
      _ ≤ v^j*v^(5-j):=mul_le_mul_of_nonneg_right hp (pow_nonneg hv0 _)
      _ = _:=by rw [←pow_add];congr 1;omega
  let S:ℝ:=u^5+u^4*v+u^3*v^2+u^2*v^3+u*v^4+v^5
  have hS0:0≤S:=by dsimp only [S];positivity
  have hS:S≤6*v^5:=by
    have h5:=hmon 5 (by norm_num)
    have h4:=hmon 4 (by norm_num)
    have h3:=hmon 3 (by norm_num)
    have h2:=hmon 2 (by norm_num)
    have h1:=hmon 1 (by norm_num)
    simp only [Nat.reduceSub,pow_zero,pow_one,mul_one] at h5 h4 h3 h2 h1
    dsimp only [S]
    linarith only [h5,h4,h3,h2,h1]
  have hsextic:|u^6-729*δ^6|≤13122*δ^7:=by
    have heq:u^6-729*δ^6=(u-v)*S:=by dsimp only [S,v];ring
    rw [heq,abs_mul,abs_of_nonneg hS0]
    calc
      _ ≤ (9*δ^2)*(6*v^5):=mul_le_mul hgap hS hS0 (by positivity)
      _ = _:=by dsimp only [v];ring
  have hu7:u^7≤2187*δ^7:=by
    have hp:=pow_le_pow_left₀ hu0 huv 7
    dsimp only [v] at hp
    nlinarith only [hp]
  have hD:|D-u^5/3240-u^6/1350|≤Cs*u^7:=by
    have h:=hbarrier δ s hδ hδ0 hs hroot
    have h10:s^10=u^5:=by dsimp only [u];ring
    have h12:s^12=u^6:=by dsimp only [u];ring
    have h14:s^14=u^7:=by dsimp only [u];ring
    rw [h10,h12,h14] at h
    exact h
  have hDerror:|D-u^5/3240-u^6/1350|≤2187*Cs*δ^7:=by
    have hm:=mul_le_mul_of_nonneg_left hu7 hCs.le
    nlinarith only [hD,hm]
  have h5div:|(u^5-(243*δ^5-2187*δ^6))/3240|≤((21870+405*Cr)/3240)*δ^7:=by
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<3240)]
    have hm:=div_le_div_of_nonneg_right hquintic (by norm_num:(0:ℝ)≤3240)
    convert hm using 1 <;>ring
  have h6div:|(u^6-729*δ^6)/1350|≤(13122/1350:ℝ)*δ^7:=by
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<1350)]
    have hm:=div_le_div_of_nonneg_right hsextic (by norm_num:(0:ℝ)≤1350)
    convert hm using 1 <;>ring
  have hidentity:D-(3/40:ℝ)*δ^5+(27/200:ℝ)*δ^6=
      ((D-u^5/3240-u^6/1350)+(u^5-(243*δ^5-2187*δ^6))/3240)+
        (u^6-729*δ^6)/1350:=by ring
  have hcoef:2187*Cs+(21870+405*Cr)/3240+(13122/1350:ℝ)≤100000*(Cs+Cr+1):=by
    nlinarith only [hCs,hCr]
  change |D-(3/40:ℝ)*δ^5+(27/200:ℝ)*δ^6|≤100000*(Cs+Cr+1)*δ^7
  rw [hidentity]
  calc
    _ ≤ (|D-u^5/3240-u^6/1350|+|(u^5-(243*δ^5-2187*δ^6))/3240|)+
          |(u^6-729*δ^6)/1350|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (2187*Cs*δ^7+((21870+405*Cr)/3240)*δ^7)+(13122/1350:ℝ)*δ^7:=
      add_le_add (add_le_add hDerror h5div) h6div
    _ = (2187*Cs+(21870+405*Cr)/3240+(13122/1350:ℝ))*δ^7:=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right hcoef (pow_nonneg hδ.le 7)

-- Coefficient audit:243/3240=3/40 and -2187/3240+729/1350=-27/200.
-- Cs and Cr remain opaque; in particular the chosen root-inversion witness100
-- is never inspected or assumed. All actual root/domain assumptions are literal.
-- This is proposed private sharp-delta proof text, UNCOMPILED, not a sealed claim.

private theorem hybrid_precise_leading_green_comparison :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        0<GJ p i ∧ 0<GD p i ∧
        |Real.log (GJ p i/GD p i)-(3/40:ℝ)*L p|≤
          C*(p.delta*L p+p.delta^4+1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hjoint⟩ := CurieWeiss.Hybrid.hybrid_joint_green_comparison
  let A := C+51
  refine ⟨A,c,K0,by dsimp only [A]; positivity,hc,hK0,?_⟩
  intro p i hp
  have hb := hjoint p i hp
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hs : s p∈Ioo (0:ℝ) 1 ∧ Real.artanh (s p)=(1+p.delta)*s p :=
    (well_characterization p.delta p.delta_pos p.delta_le).1
  have hphase := CurieWeiss.adjusted_phase_uniform_leading p.N p.delta (s p)
    p.N_pos p.delta_pos p.delta_le hs.1 hs.2
  change |(p.N:ℝ)*(wellU p-wellF p)-(3/40:ℝ)*(p.N:ℝ)*p.delta^5|≤
    42*(p.N:ℝ)*p.delta^6+4*p.delta^4+5/(p.N:ℝ) at hphase
  have hphase' : |(p.N:ℝ)*(wellU p-wellF p)-(3/40:ℝ)*L p|≤
      42*(p.delta*L p)+4*p.delta^4+5/(p.N:ℝ) := by
    calc
      _ = |(p.N:ℝ)*(wellU p-wellF p)-(3/40:ℝ)*(p.N:ℝ)*p.delta^5| := by
        congr 1
        dsimp only [L]
        ring
      _ ≤ _ := hphase
      _ = _ := by dsimp only [L]; ring
  have hD : 0≤p.delta*L p := mul_nonneg p.delta_pos.le
    (mul_nonneg (Nat.cast_nonneg p.N) (pow_nonneg p.delta_pos.le 5))
  have hQ : 0≤p.delta^4 := pow_nonneg p.delta_pos.le 4
  have hN : 0≤1/(p.N:ℝ) := (one_div_pos.mpr hn).le
  have hE : 0≤Real.exp (-c*K p) := (Real.exp_pos _).le
  have h42 : 42≤A := by dsimp only [A]; linarith only [hC]
  have h4 : 4≤A := by dsimp only [A]; linarith only [hC]
  have h5 : C+5≤A := by dsimp only [A]; linarith
  have hCA : C≤A := by dsimp only [A]; linarith
  refine ⟨hb.1,hb.2.1,?_⟩
  calc
    _ ≤ |Real.log (GJ p i/GD p i)-(p.N:ℝ)*(wellU p-wellF p)|+
      |(p.N:ℝ)*(wellU p-wellF p)-(3/40:ℝ)*L p| := abs_sub_le _ _ _
    _ ≤ C*(1/(p.N:ℝ)+Real.exp (-c*K p))+
      (42*(p.delta*L p)+4*p.delta^4+5/(p.N:ℝ)) := add_le_add hb.2.2.1 hphase'
    _ = 42*(p.delta*L p)+4*p.delta^4+(C+5)*(1/(p.N:ℝ))+C*Real.exp (-c*K p) := by ring
    _ ≤ A*(p.delta*L p)+A*p.delta^4+A*(1/(p.N:ℝ))+A*Real.exp (-c*K p) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h42 hD)
        (mul_le_mul_of_nonneg_right h4 hQ)) (mul_le_mul_of_nonneg_right h5 hN))
        (mul_le_mul_of_nonneg_right hCA hE)
    _ = _ := by ring

private theorem hybrid_refined_green_log :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p),
        K0≤CurieWeiss.Physical.K p →
        |Real.log (CurieWeiss.Physical.GJ p i/CurieWeiss.Physical.GD p i)
          -(3/40:ℝ)*CurieWeiss.Physical.L p
          +(27/200:ℝ)*p.delta*CurieWeiss.Physical.L p
          +(3/8:ℝ)*p.delta^4| ≤
        C*(p.delta^2*CurieWeiss.Physical.L p+p.delta^5+
          1/(p.N:ℝ)+Real.exp (-c*CurieWeiss.Physical.K p)) := by
  obtain ⟨Cm,c,K0,hCm,hc,hK0,hjoint⟩ := hybrid_joint_green_comparison
  obtain ⟨CD,hCD,hDall⟩ := hybrid_limiting_barrier_delta_two_terms
  obtain ⟨CB,hCB,hBall⟩ := hybrid_phase_residual_uniform_leading
  let C : ℝ := Cm+CD+2*CB+1
  refine ⟨C,c,K0,by dsimp only [C];positivity,hc,hK0,?_⟩
  intro p i hK
  let n : ℝ := p.N
  let d : ℝ := p.delta
  let D : ℝ := CurieWeiss.limitingBarrierDifference (1+d) (s p)
  let B : ℝ := CurieWeiss.phaseResidual (1+d) (s p)
  let J : ℝ := Real.log (GJ p i/GD p i)
  let E : ℝ := 1/n+Real.exp (-c*K p)
  let X : ℝ := d^2*L p
  let Y : ℝ := d^5
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hd : 0<d := p.delta_pos
  have hb0 : 0≤1+d := by linarith only [hd]
  have hb2 : 1+d≤2 := by dsimp only [d];linarith only [p.delta_le]
  have hs := (well_characterization p.delta p.delta_pos p.delta_le).1
  have hD := hDall d (s p) p.delta_pos p.delta_le hs.1 hs.2
  have hB := hBall d (s p) p.delta_pos p.delta_le hs.1 hs.2
  have hJ : |J-n*D+(1+d)*B|≤Cm*E := by
    simpa only [J,n,D,B,E,d,beta] using (hjoint p i hK).2.2.2
  have hND : |n*(D-(3/40:ℝ)*d^5+(27/200:ℝ)*d^6)|≤CD*X := by
    rw [abs_mul,abs_of_pos hn]
    calc
      _ ≤ n*(CD*d^7) := mul_le_mul_of_nonneg_left hD hn.le
      _ = CD*X := by dsimp only [X,L,n,d];ring
  have hbetaB : |(1+d)*B-(3/8:ℝ)*d^4|≤(2*CB+1)*Y := by
    have hmain : |(1+d)*(B-(3/8:ℝ)*d^4)|≤2*CB*d^5 := by
      rw [abs_mul,abs_of_nonneg hb0]
      calc
        _ ≤ (1+d)*(CB*d^5) := mul_le_mul_of_nonneg_left hB hb0
        _ ≤ 2*(CB*d^5) := mul_le_mul_of_nonneg_right hb2
          (mul_nonneg hCB.le (pow_nonneg hd.le 5))
        _ = _ := by ring
    have hshift : |(3/8:ℝ)*d^5|≤d^5 := by
      rw [abs_of_nonneg (by positivity : 0≤(3/8:ℝ)*d^5)]
      nlinarith only [pow_nonneg hd.le 5]
    have hid : (1+d)*B-(3/8:ℝ)*d^4 =
        (1+d)*(B-(3/8:ℝ)*d^4)+(3/8:ℝ)*d^5 := by ring
    rw [hid]
    calc
      _ ≤ |(1+d)*(B-(3/8:ℝ)*d^4)|+|(3/8:ℝ)*d^5| := abs_add_le _ _
      _ ≤ 2*CB*d^5+d^5 := add_le_add hmain hshift
      _ = _ := by dsimp only [Y];ring
  have hid : J-(3/40:ℝ)*L p+(27/200:ℝ)*d*L p+(3/8:ℝ)*d^4 =
      ((J-n*D+(1+d)*B)+n*(D-(3/40:ℝ)*d^5+(27/200:ℝ)*d^6))-
        ((1+d)*B-(3/8:ℝ)*d^4) := by
    dsimp only [L,n,d]
    ring
  have hE0 : 0≤E := by dsimp only [E];positivity
  have hX0 : 0≤X := by dsimp only [X,L,d];positivity
  have hY0 : 0≤Y := pow_nonneg hd.le 5
  have hCmC : Cm≤C := by dsimp only [C];linarith only [hCD,hCB]
  have hCDC : CD≤C := by dsimp only [C];linarith only [hCm,hCB]
  have hCBC : 2*CB+1≤C := by dsimp only [C];linarith only [hCm,hCD]
  change |J-(3/40:ℝ)*L p+(27/200:ℝ)*d*L p+(3/8:ℝ)*d^4| ≤
    C*(X+Y+1/n+Real.exp (-c*K p))
  rw [hid]
  calc
    _ ≤ |(J-n*D+(1+d)*B)+n*(D-(3/40:ℝ)*d^5+(27/200:ℝ)*d^6)|+
        |(1+d)*B-(3/8:ℝ)*d^4| := abs_sub _ _
    _ ≤ (|J-n*D+(1+d)*B|+|n*(D-(3/40:ℝ)*d^5+(27/200:ℝ)*d^6)|)+
        |(1+d)*B-(3/8:ℝ)*d^4| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Cm*E+CD*X)+(2*CB+1)*Y := add_le_add (add_le_add hJ hND) hbetaB
    _ ≤ (C*E+C*X)+C*Y := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hCmC hE0)
        (mul_le_mul_of_nonneg_right hCDC hX0))
      (mul_le_mul_of_nonneg_right hCBC hY0)
    _ = _ := by dsimp only [E];ring

/-
Proof audit:
- All three constants are extracted before p,i; c,K0 are exactly the joint
  witnesses. No scalar witness is opened or replaced by a numerical guess.
- beta*B error splits into beta*(B-3delta^4/8)+3delta^5/8, giving
  (2CB+1)delta^5. The factor beta is not omitted.
- Multiplication of D's remainder by N gives CD*N*delta^7, exactly
  CD*delta^2*L; delta*L is exactly N*delta^6.
- Explicit sum decomposition fixes signs: +27/200 delta L and +3/8 delta^4
  occur on the left, as in source 484–485.
- Original Physical.Parameters and all Initial nearest ties are unchanged.
- Native elaboration/kernel checks are still required; none run here.

-/

private theorem hybrid_small_signal_green :
    ∃ c:ℝ,0<c ∧
    ∀ (p:ℕ→CurieWeiss.Physical.Parameters) (i:∀n,CurieWeiss.Physical.Initial (p n)),
      Tendsto (fun n=>(p n).delta) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n=>CurieWeiss.Physical.K (p n)) atTop atTop →
      Tendsto (fun n=>CurieWeiss.Physical.L (p n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n=>(1/((p n).N:ℝ)+Real.exp (-c*CurieWeiss.Physical.K (p n)))/
        CurieWeiss.Physical.L (p n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n=>Real.log (CurieWeiss.Physical.GJ (p n) (i n)/CurieWeiss.Physical.GD (p n) (i n))/
        CurieWeiss.Physical.L (p n)) atTop (𝓝 (3/40:ℝ)) ∧
      Tendsto (fun n=>(CurieWeiss.Physical.GJ (p n) (i n)/CurieWeiss.Physical.GD (p n) (i n)-1)/
        CurieWeiss.Physical.L (p n)) atTop (𝓝 (3/40:ℝ)) := by
  obtain ⟨C,c,K0,_hC,hc,_hK0,hcompare⟩:=hybrid_precise_leading_green_comparison
  refine ⟨c,hc,?_⟩
  intro p i hdelta hK hL herror
  let d:ℕ→ℝ:=fun n=>(p n).delta
  let k:ℕ→ℝ:=fun n=>CurieWeiss.Physical.K (p n)
  let l:ℕ→ℝ:=fun n=>CurieWeiss.Physical.L (p n)
  let R:ℕ→ℝ:=fun n=>CurieWeiss.Physical.GJ (p n) (i n)/CurieWeiss.Physical.GD (p n) (i n)
  let ell:ℕ→ℝ:=fun n=>Real.log (R n)
  let er:ℕ→ℝ:=fun n=>(1/((p n).N:ℝ)+Real.exp (-c*k n))/l n
  have hd:Tendsto d atTop (𝓝 (0:ℝ)):=hdelta
  have hk:Tendsto k atTop atTop:=hK
  have hl:Tendsto l atTop (𝓝 (0:ℝ)):=hL
  have he:Tendsto er atTop (𝓝 (0:ℝ)):=herror
  have hlpos(n:ℕ):0<l n:=by
    dsimp only [l,CurieWeiss.Physical.L]
    exact mul_pos (Nat.cast_pos.mpr (p n).N_pos) (pow_pos (p n).delta_pos 5)
  have hquartIdentity(n:ℕ):d n^4/l n=d n/k n:=by
    have hn:((p n).N:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt (p n).N_pos)
    have hδ:(p n).delta≠0:=(p n).delta_pos.ne'
    dsimp only [d,l,k,CurieWeiss.Physical.L,CurieWeiss.Physical.K]
    field_simp [hn,hδ] <;>ring
  have hquart:Tendsto (fun n=>d n^4/l n) atTop (𝓝 (0:ℝ)):=
    (hd.div_atTop hk).congr' (Filter.Eventually.of_forall (fun n=>(hquartIdentity n).symm))
  have hregime:∀ᶠ n in atTop,K0≤k n:=hk.eventually (eventually_ge_atTop K0)
  have hpositive:∀ᶠ n in atTop,0<R n:=by
    filter_upwards [hregime] with n hn
    have h:=hcompare (p n) (i n) hn
    exact div_pos h.1 h.2.1
  have hnormalized:∀ᶠ n in atTop,
      |ell n/l n-(3/40:ℝ)|≤C*(d n+d n^4/l n+er n):=by
    filter_upwards [hregime] with n hn
    have hbound:= (hcompare (p n) (i n) hn).2.2
    have hid:ell n/l n-(3/40:ℝ)=(ell n-(3/40:ℝ)*l n)/l n:=by
      field_simp [(hlpos n).ne'] <;>ring
    rw [hid,abs_div,abs_of_pos (hlpos n)]
    calc
      _ ≤ (C*(d n*l n+d n^4+1/((p n).N:ℝ)+Real.exp (-c*k n)))/l n:=
        div_le_div_of_nonneg_right hbound (hlpos n).le
      _ = _:=by dsimp only [er];field_simp [(hlpos n).ne'] <;>ring
  have hmajorant:Tendsto (fun n=>C*(d n+d n^4/l n+er n)) atTop (𝓝 (0:ℝ)):=by
    simpa only [zero_add,mul_zero] using ((hd.add hquart).add he).const_mul C
  have hnormError:Tendsto (fun n=>ell n/l n-(3/40:ℝ)) atTop (𝓝 (0:ℝ)):=by
    apply squeeze_zero_norm' _ hmajorant
    exact hnormalized.mono (fun n hn=>by simpa only [Real.norm_eq_abs] using hn)
  have hnorm:Tendsto (fun n=>ell n/l n) atTop (𝓝 (3/40:ℝ)):=by
    simpa only [sub_add_cancel,zero_add] using
      hnormError.add (tendsto_const_nhds:Tendsto (fun _:ℕ=>(3/40:ℝ)) atTop (𝓝 (3/40:ℝ)))
  have hlog:Tendsto ell atTop (𝓝 (0:ℝ)):=by
    have h:Tendsto (fun n=>(ell n/l n)*l n) atTop (𝓝 (0:ℝ)):=by
      simpa only [mul_zero] using hnorm.mul hl
    exact h.congr' (Filter.Eventually.of_forall (fun n=>div_mul_cancel₀ _ (hlpos n).ne'))
  have hlogAbs:Tendsto (fun n=>|ell n|) atTop (𝓝 (0:ℝ)):=by
    simpa only [abs_zero] using hlog.abs
  have hsmall:∀ᶠ n in atTop,|ell n|≤1:=
    (hlogAbs.eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1))).mono (fun n hn=>hn.le)
  have hexpBound:∀ᶠ n in atTop,
      |(R n-1-ell n)/l n|≤(ell n/l n)^2*l n:=by
    filter_upwards [hpositive,hsmall] with n hpos hsm
    have h:=Real.abs_exp_sub_one_sub_id_le hsm
    change |Real.exp (Real.log (R n))-1-ell n|≤ell n^2 at h
    rw [Real.exp_log hpos] at h
    rw [abs_div,abs_of_pos (hlpos n)]
    calc
      _ ≤ ell n^2/l n:=div_le_div_of_nonneg_right h (hlpos n).le
      _ = _:=by field_simp [(hlpos n).ne'] <;>ring
  have hexpMajorant:Tendsto (fun n=>(ell n/l n)^2*l n) atTop (𝓝 (0:ℝ)):=by
    simpa only [mul_zero] using (hnorm.pow 2).mul hl
  have hexpError:Tendsto (fun n=>(R n-1-ell n)/l n) atTop (𝓝 (0:ℝ)):=by
    apply squeeze_zero_norm' _ hexpMajorant
    exact hexpBound.mono (fun n hn=>by simpa only [Real.norm_eq_abs] using hn)
  have hsum:Tendsto (fun n=>(R n-1-ell n)/l n+ell n/l n) atTop (𝓝 (3/40:ℝ)):=by
    simpa only [zero_add] using hexpError.add hnorm
  have hratio:Tendsto (fun n=>(R n-1)/l n) atTop (𝓝 (3/40:ℝ)):=
    hsum.congr' (Filter.Eventually.of_forall (fun n=>by ring))
  exact ⟨hnorm,hratio⟩

-- API/zero audit: Real.abs_exp_sub_one_sub_id_le (|x|≤1) gives
-- |exp x-1-x|≤x², including x=0. The only divided quantity is L>0.
-- The quadratic bound includes zero; no extra nonzero-log assumption is used.
-- No punctured composition, eventual logR≠0 assumption, or actual MFPT claim.
-- All constants C,c,K0 are obtained before sequences p/i and limit hypotheses.
-- Validation status is recorded separately; the original preparation is preserved.

private theorem physical_artanh_le_three_halves (x : ℝ)
    (hx0 : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    Real.artanh x ≤ (3/2 : ℝ)*x := by
  have hx1 : x < 1 := by linarith
  have hsq : x^2 ≤ (1/4 : ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxhalf)
      (add_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 1/2))]
  have hden : 0 < 3*(1-x^2) := by linarith only [hsq]
  have hu := (le_div_iff₀ hden).mp
    (CurieWeiss.artanh_cubic_upper x hx0 hx1)
  have hcub : x^3 ≤ x/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq hx0]
  have htarget : x^3 ≤ (x/2)*(3*(1-x^2)) := by
    nlinarith only [hcub, hx0]
  have hsmall := (div_le_iff₀ hden).mpr htarget
  have hu' := CurieWeiss.artanh_cubic_upper x hx0 hx1
  linarith only [hu', hsmall]

-- Actual source equation, with no finite-N surrogate root.
private theorem physical_finite_root_square_gap
    (beta q s r : ℝ) (hbeta0 : 0 ≤ beta) (hbeta : beta ≤ 4/3)
    (hq0 : 0 ≤ q) (hq : q ≤ 1/2)
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hsroot : Real.artanh s = beta*s)
    (hr0 : 0 < r) (hrs : r ≤ s)
    (hz : CurieWeiss.reducedSlope beta r =
      -q*CurieWeiss.localTanh beta r) :
    0 ≤ s^2-r^2 ∧ s^2-r^2 ≤ 6*q := by
  have hr1 : r < 1 := lt_of_le_of_lt hrs hs.2
  let t := CurieWeiss.localTanh beta r
  have ht0 : 0 ≤ t :=
    CurieWeiss.tanh_nonneg_of_nonneg (beta*r) (mul_nonneg hbeta0 hr0.le)
  have ht1 : t < 1 := Real.tanh_lt_one _
  have htlin : t ≤ beta*r :=
    CurieWeiss.tanh_le_self (beta*r) (mul_nonneg hbeta0 hr0.le)
  have hqt0 : 0 ≤ q*t := mul_nonneg hq0 ht0
  have hqt : q*t ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left ht1.le hq0
    nlinarith only [hh, hq]
  have htan : Real.tanh (-(CurieWeiss.thermodynamicSlope beta r)) = q*t := by
    rw [Real.tanh_neg, ← CurieWeiss.reducedSlope_eq_tanh beta r
      (show r ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hr1⟩), hz]
    dsimp only [t]
    ring
  have hinv := congrArg Real.artanh htan
  rw [Real.artanh_tanh] at hinv
  have hj : beta*r-Real.artanh r = Real.artanh (q*t) := by
    simpa only [CurieWeiss.thermodynamicSlope, neg_sub] using hinv
  have hjupper := physical_artanh_le_three_halves (q*t) hqt0 hqt
  have hbeta_r : beta*r ≤ (4/3 : ℝ)*r :=
    mul_le_mul_of_nonneg_right hbeta hr0.le
  have htbound : t ≤ (4/3 : ℝ)*r := htlin.trans hbeta_r
  have hqtbound := mul_le_mul_of_nonneg_left htbound hq0
  have hraw : beta*r-Real.artanh r ≤ 2*q*r := by
    nlinarith only [hj, hjupper, hqtbound]
  have hratio : Real.artanh s/s = beta := by
    rw [hsroot]
    field_simp [hs.1.ne']
  have hmono := CurieWeiss.artanh_ratio_cubic_monotone
    (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0,hr1⟩) hs hrs
  change Real.artanh r/r-r^2/3 ≤ Real.artanh s/s-s^2/3 at hmono
  rw [hratio] at hmono
  have hdiv : beta-Real.artanh r/r ≤ 2*q := by
    have hd : (beta*r-Real.artanh r)/r ≤ 2*q :=
      (div_le_iff₀ hr0).mpr hraw
    convert hd using 1 <;> field_simp [hr0.ne'] <;> ring
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hrs)
      (add_nonneg hs.1.le hr0.le)]
  · linarith only [hmono,hdiv]

-- Exact finite-N Mobius root bridge. All shifted factors remain literal.
private theorem physical_finite_root_reducedSlope
    (p : CurieWeiss.Physical.Parameters) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hroot : CurieWeiss.effectiveTanh p.N (1+p.delta) r = r) :
    CurieWeiss.reducedSlope (1+p.delta) r =
      -CurieWeiss.finiteQ p.N (1+p.delta)*
        CurieWeiss.localTanh (1+p.delta) r := by
  let q := CurieWeiss.finiteQ p.N (1+p.delta)
  let t := CurieWeiss.localTanh (1+p.delta) r
  have hd := (CurieWeiss.finite_factor_denominators_pos p.N (1+p.delta) r).1
  change 0 < 1-q*t^2 at hd
  have heq : (1-q)*t = r*(1-q*t^2) := by
    apply (div_eq_iff hd.ne').mp
    exact hroot
  have hden := CurieWeiss.one_sub_mul_tanh_pos (1+p.delta) r
    (by linarith only [hr.1]) hr.2.le
  change (r-t)/(1-r*t) = -q*t
  apply (div_eq_iff hden.ne').mpr
  nlinarith only [heq]

-- Actual-parameter result; every conditional analytic premise is discharged.
-- Does not choose a new carrier or define a finite-well constant.
private theorem physical_finite_well_exists_six_q
    (p : CurieWeiss.Physical.Parameters) (hK : 1 ≤ CurieWeiss.Physical.K p) :
    ∃ r : ℝ, Real.sqrt p.delta/2 ≤ r ∧ r ≤ CurieWeiss.Physical.s p ∧
      0 < r ∧ r < 1 ∧
      CurieWeiss.effectiveTanh p.N (1+p.delta) r = r ∧
      0 ≤ CurieWeiss.Physical.s p^2-r^2 ∧
      CurieWeiss.Physical.s p^2-r^2 ≤
        6*CurieWeiss.finiteQ p.N (1+p.delta) := by
  obtain ⟨r,hrlo,hrs,hr0,hr1,hroot⟩ :=
    CurieWeiss.Physical.finite_well_exists p hK
  obtain ⟨hq0,hqsmall,_⟩ := CurieWeiss.Physical.centered_q_bounds p hK
  have hs := CurieWeiss.Physical.well_characterization
    p.delta p.delta_pos p.delta_le
  have hgap := physical_finite_root_square_gap (1+p.delta)
    (CurieWeiss.finiteQ p.N (1+p.delta)) (CurieWeiss.Physical.s p) r
    (by linarith only [p.delta_pos]) (by linarith only [p.delta_le])
    hq0 (by linarith only [hqsmall]) hs.1.1 hs.1.2 hr0 hrs
    (physical_finite_root_reducedSlope p r ⟨hr0,hr1⟩ hroot)
  exact ⟨r,hrlo,hrs,hr0,hr1,hroot,hgap.1,hgap.2⟩

private theorem physical_finite_q_le_two_delta_sq
    (p : Parameters) (hK : 1≤K p) :
    CurieWeiss.finiteQ p.N (1+p.delta) ≤ 2*p.delta^2 := by
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hb0 : 0≤1+p.delta := by linarith only [p.delta_pos]
  have hb2 : 1+p.delta≤2 := by linarith only [p.delta_le]
  have hni : 1/(p.N:ℝ)≤p.delta^2 :=
    (div_le_iff₀ hn).mpr (by simpa only [K,mul_comm] using hK)
  have ht := CurieWeiss.tanh_le_self ((1+p.delta)/(p.N:ℝ))
    (div_nonneg hb0 hn.le)
  change CurieWeiss.finiteQ p.N (1+p.delta)≤2*p.delta^2
  calc
    _ ≤ (1+p.delta)/(p.N:ℝ) := ht
    _ = (1+p.delta)*(1/(p.N:ℝ)) := by ring
    _ ≤ (1+p.delta)*p.delta^2 := mul_le_mul_of_nonneg_left hni hb0
    _ ≤ _ := mul_le_mul_of_nonneg_right hb2 (sq_nonneg p.delta)

-- Internal actual-root helper: hgap is supplied by the preceding six-q proof.
private theorem physical_finite_well_square_gt_two_delta
    (p : Parameters) (hK : 1≤K p) (r : ℝ)
    (hgap : s p^2-r^2≤6*CurieWeiss.finiteQ p.N (1+p.delta)) :
    2*p.delta<r^2 := by
  have hs := (well_characterization p.delta p.delta_pos p.delta_le).1
  obtain ⟨hlo,hhi⟩ := CurieWeiss.curieWeiss_root_bounds p.delta (s p)
    p.delta_pos hs.1 hs.2
  have hd : 0<1+3*p.delta := by linarith only [p.delta_pos]
  have hcross := (div_le_iff₀ hd).mp hlo
  have hmul := mul_le_mul_of_nonneg_left hhi
    (show (0:ℝ)≤3*p.delta from mul_nonneg (by norm_num) p.delta_pos.le)
  have hslo : 3*p.delta-9*p.delta^2≤s p^2 := by
    nlinarith only [hcross,hmul]
  have hq := physical_finite_q_le_two_delta_sq p hK
  have hrlo : 3*p.delta-21*p.delta^2≤r^2 := by
    linarith only [hslo,hgap,hq]
  have hstrict : 0<p.delta*(1-21*p.delta) := mul_pos p.delta_pos
    (by linarith only [p.delta_le])
  nlinarith only [hrlo,hstrict]

private theorem physical_finite_well_barrier_shift_of_root
    (p : Parameters) (hK : 1≤K p) (r : ℝ)
    (hr0 : 0<r) (hrs : r≤s p)
    (hroot : CurieWeiss.effectiveTanh p.N (1+p.delta) r=r)
    (hgap : s p^2-r^2≤6*CurieWeiss.finiteQ p.N (1+p.delta)) :
    0≤CurieWeiss.exactPotential p.N (1+p.delta) (s p)-
        CurieWeiss.exactPotential p.N (1+p.delta) r ∧
    CurieWeiss.exactPotential p.N (1+p.delta) (s p)-
        CurieWeiss.exactPotential p.N (1+p.delta) r ≤
      12*(CurieWeiss.finiteQ p.N (1+p.delta))^2 := by
  let q := CurieWeiss.finiteQ p.N (1+p.delta)
  let t := CurieWeiss.localTanh (1+p.delta)
  let f := CurieWeiss.thermodynamicSlope (1+p.delta)
  let z := fun x : ℝ => Real.tanh (f x)
  let V := CurieWeiss.exactPotential p.N (1+p.delta)
  have hs := (well_characterization p.delta p.delta_pos p.delta_le).1
  have hr1 : r<1 := lt_of_le_of_lt hrs hs.1.2
  have hr2 := physical_finite_well_square_gt_two_delta p hK r hgap
  obtain ⟨hq0,hqsmall,_⟩ := centered_q_bounds p hK
  change 0≤q at hq0
  change q≤1/1000 at hqsmall
  have hqhalf : q≤1/2 := by linarith only [hqsmall]
  have hb0 : 0≤1+p.delta := by linarith only [p.delta_pos]
  have hb2 : 1+p.delta≤2 := by linarith only [p.delta_le]
  have hmem (x : ℝ) (hx : x∈Icc r (s p)) : x∈Ioo (-1:ℝ) 1 :=
    ⟨by linarith only [hr0,hx.1],lt_of_le_of_lt hx.2 hs.1.2⟩
  have hfder (x : ℝ) (hx : x∈Icc r (s p)) :
      HasDerivAt f (1/(1-x^2)-(1+p.delta)) x := by
    convert (CurieWeiss.hasDerivAt_artanh_exact x (hmem x hx)).sub
      ((hasDerivAt_id x).const_mul (1+p.delta)) using 1 <;>
      first | rfl | ring
  have hfnonneg (x : ℝ) (hx : x∈Icc r (s p)) :
      0≤1/(1-x^2)-(1+p.delta) := by
    have hx0 : 0≤x := hr0.le.trans hx.1
    have hxr : r^2≤x^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (add_nonneg hx0 hr0.le)]
    have hden := CurieWeiss.one_sub_sq_pos_of_mem x (hmem x hx)
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hr2,hxr,mul_nonneg p.delta_pos.le (sq_nonneg x)]
  have hfmono : MonotoneOn f (Icc r (s p)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hfder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hfder x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact hfnonneg x (interior_subset hx)
  have htm : Monotone Real.tanh :=
    monotone_of_hasDerivAt_nonneg CurieWeiss.hasDerivAt_tanh_exact
      (fun x => (sub_pos.mpr (Real.tanh_sq_lt_one x)).le)
  have hzroot : z r = -q*t r := by
    rw [show z r=CurieWeiss.reducedSlope (1+p.delta) r from
      (CurieWeiss.reducedSlope_eq_tanh (1+p.delta) r ⟨by linarith,hr1⟩).symm]
    exact physical_finite_root_reducedSlope p r ⟨hr0,hr1⟩ hroot
  have hzs : z (s p)=0 := by
    have hfs : f (s p)=0 := sub_eq_zero.mpr hs.2
    simp only [z,hfs,Real.tanh_zero]
  have hrmem : r∈Icc r (s p) := ⟨le_rfl,hrs⟩
  have hsmem : s p∈Icc r (s p) := ⟨hrs,le_rfl⟩
  have hslope (x : ℝ) (hx : x∈Icc r (s p)) :
      0≤-CurieWeiss.exactDrift p.N (1+p.delta) x/
        CurieWeiss.exactAmplitude p.N (1+p.delta) x ∧
      -CurieWeiss.exactDrift p.N (1+p.delta) x/
        CurieWeiss.exactAmplitude p.N (1+p.delta) x≤4*q*x := by
    have hx0 : 0≤x := hr0.le.trans hx.1
    have ht0 : 0≤t x := CurieWeiss.tanh_nonneg_of_nonneg _ (mul_nonneg hb0 hx0)
    have ht1 : t x≤1 := (Real.tanh_lt_one _).le
    have htlin : t x≤(1+p.delta)*x :=
      CurieWeiss.tanh_le_self _ (mul_nonneg hb0 hx0)
    have htrx : t r≤t x := htm (mul_le_mul_of_nonneg_left hx.1 hb0)
    have hzx : z r≤z x := htm (hfmono hrmem hx hx.1)
    have hzx0 : z x≤0 := by
      have hh := htm (hfmono hx hsmem hx.2)
      change z x≤z (s p) at hh
      rwa [hzs] at hh
    have hzlow : -1≤z x := (Real.neg_one_lt_tanh _).le
    have hqt0 : 0≤q*t x := mul_nonneg hq0 ht0
    have hqtq : q*t x≤q := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ht1 hq0
    have hdlo : 1-q≤1+q*t x*z x := by
      have hh := mul_le_mul_of_nonneg_left hzlow hqt0
      nlinarith only [hh,hqtq]
    have hdhalf : 1/2≤1+q*t x*z x := by linarith only [hdlo,hqhalf]
    have hdpos : 0<1+q*t x*z x := by linarith only [hdhalf]
    have hnum0 : 0≤z x+q*t x := by
      have hh := mul_le_mul_of_nonneg_left htrx hq0
      rw [hzroot] at hzx
      linarith only [hzx,hh]
    have hnum : z x+q*t x≤2*q*x := by
      have hh := mul_le_mul_of_nonneg_left htlin hq0
      have hh2 := mul_le_mul_of_nonneg_right hb2 (mul_nonneg hq0 hx0)
      nlinarith only [hzx0,hh,hh2]
    rw [CurieWeiss.exact_potential_slope_mobius p.N (1+p.delta) x p.N_pos
      (hmem x hx).1.le (hmem x hx).2.le,
      CurieWeiss.reducedSlope_eq_tanh (1+p.delta) x (hmem x hx)]
    change 0≤(z x+q*t x)/(1+q*t x*z x) ∧
      (z x+q*t x)/(1+q*t x*z x)≤4*q*x
    constructor
    · exact div_nonneg hnum0 hdpos.le
    · apply (div_le_iff₀ hdpos).mpr
      have hh := mul_le_mul_of_nonneg_left hdhalf
        (show (0:ℝ)≤4*q*x from mul_nonneg (mul_nonneg (by norm_num) hq0) hx0)
      nlinarith only [hnum,hh]
  have hVder (x : ℝ) (hx : x∈Icc r (s p)) :=
    CurieWeiss.hasDerivAt_exactPotential p.N (1+p.delta) x p.N_pos (hmem x hx)
  have hVmono : MonotoneOn V (Icc r (s p)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hVder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hVder x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact (hslope x (interior_subset hx)).1
  have hUder (x : ℝ) (hx : x∈Icc r (s p)) :
      HasDerivAt (fun y => 2*q*y^2-V y)
        (4*q*x-(-CurieWeiss.exactDrift p.N (1+p.delta) x/
          CurieWeiss.exactAmplitude p.N (1+p.delta) x)) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul (2*q)).sub (hVder x hx)) using 1 <;>
      (try simp only [id_eq]) <;> first | rfl | ring
  have hUmono : MonotoneOn (fun y => 2*q*y^2-V y) (Icc r (s p)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hUder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hUder x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact sub_nonneg.mpr (hslope x (interior_subset hx)).2
  have hnonneg := hVmono hrmem hsmem hrs
  have hupper := hUmono hrmem hsmem hrs
  have hlast := mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num : (0:ℝ)≤2) hq0)
  change 0≤V (s p)-V r ∧ V (s p)-V r≤12*q^2
  constructor
  · exact sub_nonneg.mpr hnonneg
  · change 2*q*(s p^2-r^2)≤2*q*(6*q) at hlast
    nlinarith only [hupper,hlast]

-- Actual witness-level assembly: no independent root or gap hypothesis remains.
private theorem physical_finite_well_exists_barrier_shift
    (p : Parameters) (hK : 1≤K p) :
    ∃ r : ℝ, Real.sqrt p.delta/2≤r ∧ r≤s p ∧ 0<r ∧ r<1 ∧
      CurieWeiss.effectiveTanh p.N (1+p.delta) r=r ∧
      2*p.delta<r^2 ∧
      0≤CurieWeiss.exactPotential p.N (1+p.delta) (s p)-
        CurieWeiss.exactPotential p.N (1+p.delta) r ∧
      CurieWeiss.exactPotential p.N (1+p.delta) (s p)-
        CurieWeiss.exactPotential p.N (1+p.delta) r≤
        12*(CurieWeiss.finiteQ p.N (1+p.delta))^2 := by
  obtain ⟨r,hrlo,hrs,hr0,hr1,hroot,_,hgap⟩ :=
    physical_finite_well_exists_six_q p hK
  have hr2 := physical_finite_well_square_gt_two_delta p hK r hgap
  have hbar := physical_finite_well_barrier_shift_of_root p hK r hr0 hrs hroot hgap
  exact ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,hbar.1,hbar.2⟩

private theorem physical_actual_curvature_of_reduced_root
    (p:CurieWeiss.Physical.Parameters) (r:ℝ) (hr:r∈Ioo (0:ℝ) 1)
    (hr2:2*p.delta<r^2)
    (hroot:CurieWeiss.reducedSlope (1+p.delta) r=
      -CurieWeiss.finiteQ p.N (1+p.delta)*CurieWeiss.localTanh (1+p.delta) r) :
    0<deriv (deriv (CurieWeiss.exactPotential p.N (1+p.delta))) r := by
  let β:ℝ:=1+p.delta
  let q:ℝ:=CurieWeiss.finiteQ p.N β
  let f:ℝ→ℝ:=CurieWeiss.thermodynamicSlope β
  let t:ℝ→ℝ:=CurieWeiss.localTanh β
  let z:ℝ→ℝ:=CurieWeiss.reducedSlope β
  let g:ℝ:=1/(1-r^2)-β
  let dz:ℝ:=(1-z r^2)*g
  let dt:ℝ:=(1-t r^2)*β
  let Num:ℝ→ℝ:=fun x=>z x+q*t x
  let Den:ℝ→ℝ:=fun x=>1+q*t x*z x
  let dn:ℝ:=dz+q*dt
  let dd:ℝ:=(q*dt)*z r+(q*t r)*dz
  let κ:ℝ:=dn/Den r
  have hrphys:r∈Ioo (-1:ℝ) 1:=⟨by linarith only [hr.1],hr.2⟩
  have hβ:0<β:=by dsimp only [β];linarith only [p.delta_pos]
  have hn:0<(p.N:ℝ):=Nat.cast_pos.mpr p.N_pos
  have hq:0≤q:=CurieWeiss.tanh_nonneg_of_nonneg _ (div_nonneg hβ.le hn.le)
  have hrad:0<1-r^2:=by
    have hp:0<1-r:=by linarith only [hr.2]
    have hm:0<1+r:=by linarith only [hr.1]
    nlinarith only [mul_pos hp hm]
  have hg:0<g:=by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hrad).2
    dsimp only [β]
    have hp:=mul_nonneg p.delta_pos.le (sq_nonneg r)
    nlinarith only [hr2,p.delta_pos,hp]
  have hf:HasDerivAt f g r:=by
    have hh:=(CurieWeiss.hasDerivAt_artanh_exact r hrphys).sub
      ((hasDerivAt_id r).const_mul β)
    convert hh using 1
    · funext x
      simp only [f,CurieWeiss.thermodynamicSlope,Pi.sub_apply,id_eq]
    · simp only [g,id_eq,mul_one]
  have hzEq:z r=Real.tanh (f r):=CurieWeiss.reducedSlope_eq_tanh β r hrphys
  have hzRaw:HasDerivAt (fun x=>Real.tanh (f x)) dz r:=by
    have hh:=(CurieWeiss.hasDerivAt_tanh_exact (f r)).comp r hf
    dsimp only [dz]
    rw [hzEq]
    exact hh
  have hzD:HasDerivAt z dz r:=by
    apply hzRaw.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hrphys] with x hx
    exact CurieWeiss.reducedSlope_eq_tanh β x hx
  have htD:HasDerivAt t dt r:=by
    have hh:=(CurieWeiss.hasDerivAt_tanh_exact (β*r)).comp r ((hasDerivAt_id r).const_mul β)
    convert hh using 1
    · funext x
      rfl
    · simp only [dt,t,CurieWeiss.localTanh,id_eq,mul_one]
  have hzAbs:|z r|<1:=by rw [hzEq];exact Real.abs_tanh_lt_one _
  have htAbs:|t r|<1:=by
    simpa only [t,CurieWeiss.localTanh] using Real.abs_tanh_lt_one (β*r)
  have hzFactor:0<1-z r^2:=by
    have hh:=abs_lt.mp hzAbs
    have hp:=mul_pos (by linarith only [hh.2]:0<1-z r) (by linarith only [hh.1]:0<1+z r)
    nlinarith only [hp]
  have htFactor:0<1-t r^2:=by
    have hh:=abs_lt.mp htAbs
    have hp:=mul_pos (by linarith only [hh.2]:0<1-t r) (by linarith only [hh.1]:0<1+t r)
    nlinarith only [hp]
  have hdz:0<dz:=mul_pos hzFactor hg
  have hdt:0<dt:=mul_pos htFactor hβ
  have hdn:0<dn:=add_pos_of_pos_of_nonneg hdz (mul_nonneg hq hdt.le)
  have hDen:0<Den r:=CurieWeiss.reduced_denominator_pos p.N β r p.N_pos hrphys.1.le hrphys.2.le
  have hNum:Num r=0:=by
    change z r+q*t r=0
    change z r= -q*t r at hroot
    rw [hroot]
    ring
  have hnD:HasDerivAt Num dn r:=hzD.add (htD.const_mul q)
  have hdD:HasDerivAt Den dd r:=((htD.const_mul q).mul hzD).const_add 1
  have hquotient:HasDerivAt (fun x=>Num x/Den x) κ r:=by
    have hh:=hnD.div hdD hDen.ne'
    have heq:(dn*Den r-Num r*dd)/(Den r)^2=κ:=by
      rw [hNum]
      dsimp only [κ]
      field_simp [hDen.ne'] <;>ring
    exact hh.congr_deriv heq
  have hactual:HasDerivAt (deriv (CurieWeiss.exactPotential p.N β)) κ r:=by
    apply hquotient.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hrphys] with x hx
    rw [(CurieWeiss.hasDerivAt_exactPotential p.N β x p.N_pos hx).deriv]
    exact CurieWeiss.exact_potential_slope_mobius p.N β x p.N_pos hx.1.le hx.2.le
  have hκ:0<κ:=div_pos hdn hDen
  rw [hactual.deriv]
  exact hκ

-- Actual witness assembly. The predecessor below is a genuine existential
-- from physical_barrier_shift_20261215.txt, not an assumed curvature estimate.
private theorem physical_finite_well_exists_positive_curvature
    (p:CurieWeiss.Physical.Parameters) (hK:1≤CurieWeiss.Physical.K p) :
    ∃ r:ℝ,0<r ∧ r<CurieWeiss.Physical.s p ∧
      CurieWeiss.effectiveTanh p.N (1+p.delta) r=r ∧ 2*p.delta<r^2 ∧
      0<deriv (deriv (CurieWeiss.exactPotential p.N (1+p.delta))) r ∧
      0≤CurieWeiss.exactPotential p.N (1+p.delta) (CurieWeiss.Physical.s p)-
        CurieWeiss.exactPotential p.N (1+p.delta) r ∧
      CurieWeiss.exactPotential p.N (1+p.delta) (CurieWeiss.Physical.s p)-
        CurieWeiss.exactPotential p.N (1+p.delta) r≤
        12*(CurieWeiss.finiteQ p.N (1+p.delta))^2 := by
  obtain ⟨r,_hrlo,hrs,hr0,hr1,hroot,hr2,hbar0,hbar⟩:=physical_finite_well_exists_barrier_shift p hK
  have hz:=physical_finite_root_reducedSlope p r ⟨hr0,hr1⟩ hroot
  have hcurv:=physical_actual_curvature_of_reduced_root p r ⟨hr0,hr1⟩ hr2 hz
  have hzero: -CurieWeiss.exactDrift p.N (1+p.delta) r/
      CurieWeiss.exactAmplitude p.N (1+p.delta) r=0:=by
    rw [CurieWeiss.exact_potential_slope p.N (1+p.delta) r p.N_pos
      (by linarith only [hr0]) hr1.le,hroot,sub_self,zero_div]
  have hrsStrict:r<CurieWeiss.Physical.s p:=by
    apply lt_of_le_of_ne hrs
    intro heq
    rw [heq,CurieWeiss.Physical.exact_slope_at_entropy_well p] at hzero
    change CurieWeiss.finiteQ p.N (1+p.delta)*CurieWeiss.Physical.s p=0 at hzero
    have hqpos : 0<CurieWeiss.finiteQ p.N (1+p.delta) := by
      have harg : 0<(1+p.delta)/(p.N:ℝ) := div_pos
        (by linarith only [p.delta_pos]) (Nat.cast_pos.mpr p.N_pos)
      change 0<Real.tanh ((1+p.delta)/(p.N:ℝ))
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr harg) (Real.cosh_pos _)
    have hpos:=mul_pos hqpos (CurieWeiss.Physical.s_mem_Ioo p).1
    linarith only [hzero,hpos]
  exact ⟨r,hr0,hrsStrict,hroot,hr2,hcurv,hbar0,hbar⟩

-- Audit: z'= (1-z²)*(1/(1-r²)-beta)>0, q*t'≥0, numerator=0,
-- Den>0. The quotient derivative is transferred to deriv(actual exactPotential)
-- through its genuine FTC derivative and exact Mobius identity on a neighborhood.
-- Thus the conclusion is actual V_N''(r)>0, not curvature of a proxy phase.
-- All r/root/square conditions of the internal lemma are discharged by the
-- actual witness assembly; no curvature hypothesis/fallback/public carrier.
-- Validation is recorded separately; the original preparation remains preserved.

private theorem physical_finite_well_exact_barrier_cancellation :
    ∃ C K0 : ℝ, 0<C ∧ 0<K0 ∧ 1≤K0 ∧
      ∀ p : Parameters, K0≤K p →
      ∃ r : ℝ, Real.sqrt p.delta/2≤r ∧ r≤s p ∧ 0<r ∧ r<1 ∧
        CurieWeiss.effectiveTanh p.N (1+p.delta) r=r ∧
        2*p.delta<r^2 ∧
        0≤CurieWeiss.exactPotential p.N (beta p) (s p)-
          CurieWeiss.exactPotential p.N (beta p) r ∧
        CurieWeiss.exactPotential p.N (beta p) (s p)-
          CurieWeiss.exactPotential p.N (beta p) r≤
          12*(CurieWeiss.finiteQ p.N (beta p))^2 ∧
        |(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) r-wellF p)-
          (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p)-
          Real.log (Real.cosh (beta p*s p))+
          beta p*CurieWeiss.phaseResidual (beta p) (s p)|≤C/(p.N:ℝ) := by
  obtain ⟨Cr,Kr,hCr,hKr,hres⟩ := residual_uniform_bounds
  refine ⟨Cr+24,max Kr 1,by linarith only [hCr],
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _),
    le_max_right _ _,?_⟩
  intro p hp
  have hpKr : Kr≤K p := (le_max_left Kr 1).trans hp
  have hp1 : 1≤K p := (le_max_right Kr 1).trans hp
  obtain ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,hshift0,hshift⟩ :=
    physical_finite_well_exists_barrier_shift p hp1
  refine ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,hshift0,hshift,?_⟩
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hq2 : (p.N:ℝ)*(CurieWeiss.finiteQ p.N (beta p))^2≤2/(p.N:ℝ) := by
    simpa only [beta] using
      (CurieWeiss.finiteQ_uniform_bounds p.N p.delta p.N_pos p.delta_pos p.delta_le).2.2.2.2
  have hreswell := (hres p hpKr).2
  have hshiftabs : |(p.N:ℝ)*
      (CurieWeiss.exactPotential p.N (beta p) (s p)-
        CurieWeiss.exactPotential p.N (beta p) r)|≤24/(p.N:ℝ) := by
    have hnonneg : 0 ≤ (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
        CurieWeiss.exactPotential p.N (beta p) r) := mul_nonneg hn.le hshift0
    rw [abs_of_nonneg hnonneg]
    calc
      _ ≤ (p.N:ℝ)*(12*(CurieWeiss.finiteQ p.N (beta p))^2) :=
        mul_le_mul_of_nonneg_left hshift hn.le
      _ = 12*((p.N:ℝ)*(CurieWeiss.finiteQ p.N (beta p))^2) := by ring
      _ ≤ 12*(2/(p.N:ℝ)) := mul_le_mul_of_nonneg_left hq2 (by norm_num)
      _ = _ := by ring
  have hL := limitingPotential_well_sub_F p
  have hid :
      (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) r-wellF p)-
        (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p)-
        Real.log (Real.cosh (beta p*s p))+
        beta p*CurieWeiss.phaseResidual (beta p) (s p) =
      (finiteResidual p (wellCoordinate p)+
        beta p*CurieWeiss.phaseResidual (beta p) (s p))-
      (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
        CurieWeiss.exactPotential p.N (beta p) r) := by
    rw [←hL]
    dsimp only [finiteResidual,CurieWeiss.Physical.V,
      CurieWeiss.Physical.H,wellCoordinate]
    ring
  rw [hid]
  calc
    _ ≤ |finiteResidual p (wellCoordinate p)+
          beta p*CurieWeiss.phaseResidual (beta p) (s p)|+
        |(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
          CurieWeiss.exactPotential p.N (beta p) r)| := abs_sub _ _
    _ ≤ Cr/(p.N:ℝ)+24/(p.N:ℝ) := add_le_add hreswell hshiftabs
    _ = (Cr+24)/(p.N:ℝ) := by ring

private theorem physical_log_cosh_entropy_root_identity (δ s : ℝ)
    (hs : s∈Ioo (0:ℝ) 1)
    (hroot : Real.artanh s=(1+δ)*s) :
    Real.log (Real.cosh ((1+δ)*s))=-(1/2:ℝ)*Real.log (1-s^2) := by
  have hw : s∈Ioo (-1:ℝ) 1 := ⟨by linarith only [hs.1],hs.2⟩
  have hd := CurieWeiss.one_sub_sq_pos_of_mem s hw
  rw [←hroot,Real.cosh_artanh hw,
    Real.log_div (by norm_num : (1:ℝ)≠0) (Real.sqrt_pos_of_pos hd).ne',
    Real.log_one,Real.log_sqrt hd.le]
  ring

private theorem physical_log_cosh_quartic_remainder (u : ℝ) (hu : 0≤u) :
    |Real.log (Real.cosh u)-u^2/2|≤u^4/12 := by
  let H := fun x : ℝ => x^4/12-x^2/2+Real.log (Real.cosh x)
  have hd (x : ℝ) : HasDerivAt H (x^3/3-x+Real.tanh x) x := by
    convert ((((hasDerivAt_id x).pow 4).div_const 12).sub
      (((hasDerivAt_id x).pow 2).div_const 2)).add
      ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne') using 1
    · funext y
      simp only [H,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp only [id_eq,Real.tanh_eq_sinh_div_cosh]
      ring
  have hm : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have hh := CurieWeiss.sub_tanh_le_cubic x (interior_subset hx)
    linarith only [hh]
  have hH := hm (by simp) hu hu
  have hlo : 0≤u^4/12-u^2/2+Real.log (Real.cosh u) := by
    simpa [H] using hH
  have hup := (CurieWeiss.log_cosh_quadratic_bounds u hu).2
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  linarith only [hlo]

private theorem physical_log_cosh_entropy_root_leading :
    ∃ C : ℝ,0<C ∧ ∀ δ s : ℝ,0<δ → δ≤1/100 →
      s∈Ioo (0:ℝ) 1 → Real.artanh s=(1+δ)*s →
      |Real.log (Real.cosh ((1+δ)*s))-(3/2:ℝ)*δ|≤C*δ^2 := by
  refine ⟨30,by norm_num,?_⟩
  intro δ s hδ hδmax hs hroot
  obtain ⟨hrootlo,hrootup⟩ := CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot
  have hb0 : 0≤1+δ := by linarith only [hδ]
  have hb2 : 1+δ≤2 := by linarith only [hδmax]
  have hd1 : δ≤1 := hδmax.trans (by norm_num)
  have hden : 0<1+3*δ := by linarith only [hδ]
  have hcross := (div_le_iff₀ hden).mp hrootlo
  have hmul := mul_le_mul_of_nonneg_left hrootup
    (by positivity : 0≤3*δ)
  have hslo : 3*δ-9*δ^2≤s^2 := by nlinarith only [hcross,hmul]
  let x := (1+δ)*s
  have hx0 : 0≤x := mul_nonneg hb0 hs.1.le
  have hbsq : (1+δ)^2≤1+3*δ := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hd1)]
  have hbsq0 : 1≤(1+δ)^2 := by nlinarith only [hδ,sq_nonneg δ]
  have hxlo : 3*δ-9*δ^2≤x^2 := by
    have hh := mul_le_mul_of_nonneg_right hbsq0 (sq_nonneg s)
    dsimp only [x]
    nlinarith only [hh,hslo]
  have hxhi : x^2≤3*δ+9*δ^2 := by
    have hh := mul_le_mul hbsq hrootup (sq_nonneg s)
      (by positivity : 0≤1+3*δ)
    dsimp only [x]
    nlinarith only [hh]
  have hxquad : |x^2/2-(3/2:ℝ)*δ|≤9*δ^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hxlo,hxhi,sq_nonneg δ]
  have hx12 : x^2≤12*δ := by
    have hb4 : (1+δ)^2≤4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb2)
        (add_nonneg hb0 (by norm_num : (0:ℝ)≤2))]
    have hh := mul_le_mul hb4 hrootup (sq_nonneg s) (by norm_num : (0:ℝ)≤4)
    dsimp only [x]
    nlinarith only [hh]
  have hx4 : x^4≤144*δ^2 := by
    have hh := mul_le_mul hx12 hx12 (sq_nonneg x) (by positivity : 0≤12*δ)
    nlinarith only [hh]
  have hrem := physical_log_cosh_quartic_remainder x hx0
  have herr : |Real.log (Real.cosh x)-x^2/2|≤12*δ^2 := by
    linarith only [hrem,hx4]
  change |Real.log (Real.cosh x)-(3/2:ℝ)*δ|≤30*δ^2
  calc
    _ ≤ |Real.log (Real.cosh x)-x^2/2|+|x^2/2-(3/2:ℝ)*δ| := abs_sub_le _ _ _
    _ ≤ 12*δ^2+9*δ^2 := add_le_add herr hxquad
    _ ≤ _ := by nlinarith only [sq_nonneg δ]

private theorem physical_finite_well_leading_barrier :
    ∃ C K0:ℝ,0<C ∧ 0<K0 ∧ 1≤K0 ∧
    ∀ p:CurieWeiss.Physical.Parameters,K0≤CurieWeiss.Physical.K p →
    ∃ r:ℝ,Real.sqrt p.delta/2≤r ∧ r≤CurieWeiss.Physical.s p ∧ 0<r ∧ r<1 ∧
      CurieWeiss.effectiveTanh p.N (1+p.delta) r=r ∧ 2*p.delta<r^2 ∧
      |CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) r-CurieWeiss.Physical.wellF p-
        (3/40:ℝ)*p.delta^5-(3/2:ℝ)*p.delta/(p.N:ℝ)|≤
        C*(p.delta^6+p.delta^2/(p.N:ℝ)+1/(p.N:ℝ)^2) := by
  obtain ⟨Cp,K0,hCp,hK0,hK01,hcancel⟩:=physical_finite_well_exact_barrier_cancellation
  obtain ⟨Ch,hCh,hlog⟩:=physical_log_cosh_entropy_root_leading
  let C:ℝ:=Cp+Ch+48
  have hC:0<C:=by dsimp only [C];positivity
  refine ⟨C,K0,hC,hK0,hK01,?_⟩
  intro p hp
  obtain ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,_hshift0,_hshift,herr⟩:=hcancel p hp
  refine ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,?_⟩
  let n:ℝ:=p.N
  let d:ℝ:=p.delta
  let V:ℝ:=CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) r-CurieWeiss.Physical.wellF p
  let D:ℝ:=CurieWeiss.limitingBarrierDifference (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)
  let H:ℝ:=Real.log (Real.cosh (CurieWeiss.Physical.beta p*CurieWeiss.Physical.s p))
  let B:ℝ:=CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)
  let E:ℝ:=n*V-n*D-H+CurieWeiss.Physical.beta p*B
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hd:0<d:=p.delta_pos
  have hd1:d≤1:=p.delta_le.trans (by norm_num)
  have hchar:=CurieWeiss.Physical.well_characterization p.delta p.delta_pos p.delta_le
  have hD:|D-(3/40:ℝ)*d^5|≤42*d^6:=
    CurieWeiss.limitingBarrier_uniform_leading p.delta (CurieWeiss.Physical.s p)
      p.delta_pos p.delta_le hchar.1.1 hchar.1.2
  have hH:|H-(3/2:ℝ)*d|≤Ch*d^2:=
    hlog p.delta (CurieWeiss.Physical.s p) p.delta_pos p.delta_le hchar.1.1 hchar.1.2
  have hB:0≤B ∧ B≤3*d^4:=
    CurieWeiss.phaseResidual_uniform_bound p.delta (CurieWeiss.Physical.s p)
      p.delta_pos p.delta_le hchar.1.1 hchar.1.2
  have hbeta0:0≤CurieWeiss.Physical.beta p:=by
    unfold CurieWeiss.Physical.beta
    linarith only [p.delta_pos]
  have hbeta2:CurieWeiss.Physical.beta p≤2:=by
    unfold CurieWeiss.Physical.beta
    linarith only [p.delta_le]
  have hd2:d^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ hd.le hd1 2
  have hd4:d^4≤d^2:=by
    have hm:=mul_le_mul_of_nonneg_left hd2 (sq_nonneg d)
    nlinarith only [hm]
  have hbetaB0:0≤CurieWeiss.Physical.beta p*B:=mul_nonneg hbeta0 hB.1
  have hbetaB:CurieWeiss.Physical.beta p*B≤6*d^2:=by
    have hm:=mul_le_mul hbeta2 hB.2 hB.1 (by norm_num:(0:ℝ)≤2)
    nlinarith only [hm,hd4]
  have hHB:|H-CurieWeiss.Physical.beta p*B-(3/2:ℝ)*d|≤(Ch+6)*d^2:=by
    have hid:H-CurieWeiss.Physical.beta p*B-(3/2:ℝ)*d=
        (H-(3/2:ℝ)*d)-CurieWeiss.Physical.beta p*B:=by ring
    rw [hid]
    have htri:=abs_sub (H-(3/2:ℝ)*d) (CurieWeiss.Physical.beta p*B)
    rw [abs_of_nonneg hbetaB0] at htri
    nlinarith only [htri,hH,hbetaB]
  have hE:|E|≤Cp/n:=herr
  have hEn:|E/n|≤Cp/n^2:=by
    rw [abs_div,abs_of_pos hn]
    calc
      _ ≤ (Cp/n)/n:=div_le_div_of_nonneg_right hE hn.le
      _ = _:=by field_simp [hn.ne'] <;>ring
  have hHBn:|(H-CurieWeiss.Physical.beta p*B-(3/2:ℝ)*d)/n|≤(Ch+6)*d^2/n:=by
    rw [abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right hHB hn.le
  have hid:V-(3/40:ℝ)*d^5-(3/2:ℝ)*d/n=
      (E/n+(D-(3/40:ℝ)*d^5))+(H-CurieWeiss.Physical.beta p*B-(3/2:ℝ)*d)/n:=by
    dsimp only [E]
    field_simp [hn.ne'] <;>ring
  have hraw:|V-(3/40:ℝ)*d^5-(3/2:ℝ)*d/n|≤
      (Cp/n^2+42*d^6)+(Ch+6)*d^2/n:=by
    rw [hid]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hEn hD)) hHBn)
  have hC42:(42:ℝ)≤C:=by dsimp only [C];linarith only [hCp,hCh]
  have hCpC:Cp≤C:=by dsimp only [C];linarith only [hCh]
  have hChC:Ch+6≤C:=by dsimp only [C];linarith only [hCp]
  have hcost1:Cp/n^2≤C*(1/n^2):=by
    have hm:=mul_le_mul_of_nonneg_right hCpC (by positivity:0≤1/n^2)
    convert hm using 1 <;>ring
  have hcost2:42*d^6≤C*d^6:=mul_le_mul_of_nonneg_right hC42 (pow_nonneg hd.le 6)
  have hcost3:(Ch+6)*d^2/n≤C*(d^2/n):=by
    have hm:=mul_le_mul_of_nonneg_right hChC (div_nonneg (sq_nonneg d) hn.le)
    convert hm using 1 <;>ring
  change |V-(3/40:ℝ)*d^5-(3/2:ℝ)*d/n|≤C*(d^6+d^2/n+1/n^2)
  calc
    _ ≤ (Cp/n^2+42*d^6)+(Ch+6)*d^2/n:=hraw
    _ ≤ (C*(1/n^2)+C*d^6)+C*(d^2/n):=add_le_add (add_le_add hcost1 hcost2) hcost3
    _ = _:=by ring

-- Constant note: C=Cphys+Clog+48 is fully opaque-safe. If a separate genuine
-- explicit bound |logH-1.5delta|<=30delta² is exported as a private theorem,
-- this becomes Cphys+78. The existential theorem's proof witness30 is NOT
-- available by treating the existential constant as definitionally30.
-- No process/Wiener law or canonically chosen finite-well definition is used.
-- The existential actual root/range/square conditions are retained literally.
-- Conditional M=Ndelta⁴ limit arithmetic is intentionally not claimed here:
-- an actual sequence r_n additionally needs its root witnesses/uniqueness
-- discharged before interpreting a scalar limit as the physical model.

private theorem physical_A_integral_identity (β s : ℝ)
    (hβ : β≠0) (hs : s∈Ioo (0:ℝ) 1) :
    (∫ x in (0:ℝ)..s,CurieWeiss.localTanh β x*
      (1-CurieWeiss.reducedSlope β x^2)) =
      Real.log (Real.cosh (β*s))/β-CurieWeiss.phaseResidual β s := by
  have hsub : Icc (0:ℝ) s⊆Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith only [hx.1],hx.2.trans hs.2.le⟩
  have ht : IntervalIntegrable (CurieWeiss.localTanh β) volume 0 s :=
    (CurieWeiss.continuous_localTanh β).intervalIntegrable 0 s
  have hB : IntervalIntegrable (CurieWeiss.phaseResidualIntegrand β) volume 0 s :=
    ((CurieWeiss.continuous_localTanh β).continuousOn.mul
      (((CurieWeiss.continuousOn_reducedSlope β).mono hsub).pow 2)).intervalIntegrable_of_Icc hs.1.le
  calc
    _ = ∫ x in (0:ℝ)..s,CurieWeiss.localTanh β x-
        CurieWeiss.phaseResidualIntegrand β x := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only [CurieWeiss.phaseResidualIntegrand]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ht hB,CurieWeiss.integral_localTanh β s hβ]
      rfl

-- This bound is stronger in scope than needed: no entropy-root equality is
-- necessary, only beta>=0 and 0<s<1. Literal reducedSlope remains essential.
private theorem physical_A_integral_abs_le_one (β s : ℝ)
    (hβ : 0≤β) (hs : s∈Ioo (0:ℝ) 1) :
    |∫ x in (0:ℝ)..s,CurieWeiss.localTanh β x*
      (1-CurieWeiss.reducedSlope β x^2)|≤1 := by
  let A := fun x : ℝ => CurieWeiss.localTanh β x*
    (1-CurieWeiss.reducedSlope β x^2)
  have hsub : Icc (0:ℝ) s⊆Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith only [hx.1],hx.2.trans hs.2.le⟩
  have hInt : IntervalIntegrable A volume 0 s :=
    ((CurieWeiss.continuous_localTanh β).continuousOn.mul
      (continuousOn_const.sub
        (((CurieWeiss.continuousOn_reducedSlope β).mono hsub).pow 2))).intervalIntegrable_of_Icc hs.1.le
  have hpoint (x : ℝ) (hx : x∈Icc (0:ℝ) s) : 0≤A x ∧ A x≤1 := by
    have ht0 : 0≤CurieWeiss.localTanh β x :=
      CurieWeiss.tanh_nonneg_of_nonneg _ (mul_nonneg hβ hx.1)
    have ht1 : CurieWeiss.localTanh β x≤1 := (Real.tanh_lt_one _).le
    have hz2 : CurieWeiss.reducedSlope β x^2≤1 := by
      rw [CurieWeiss.reducedSlope_eq_tanh β x
        (show x∈Ioo (-1:ℝ) 1 from ⟨by linarith only [hx.1],hx.2.trans_lt hs.2⟩)]
      exact (Real.tanh_sq_lt_one _).le
    have hz0 : 0≤1-CurieWeiss.reducedSlope β x^2 := sub_nonneg.mpr hz2
    have hz1 : 1-CurieWeiss.reducedSlope β x^2≤1 :=
      sub_le_self _ (sq_nonneg _)
    constructor
    · exact mul_nonneg ht0 hz0
    · have hh := mul_le_mul ht1 hz1 hz0 (by norm_num : (0:ℝ)≤1)
      simpa only [A,one_mul] using hh
  have hlo : 0≤∫ x in (0:ℝ)..s,A x :=
    intervalIntegral.integral_nonneg hs.1.le (fun x hx => (hpoint x hx).1)
  have hup := intervalIntegral.integral_mono_on hs.1.le hInt
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 s)
    (fun x hx => (hpoint x hx).2)
  have hups : (∫ x in (0:ℝ)..s,A x)≤s := by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using hup
  change |∫ x in (0:ℝ)..s,A x|≤1
  rw [abs_of_nonneg hlo]
  exact hups.trans hs.2.le

-- N>=2 follows from the original positive even-N carrier, without K growth.
private theorem physical_q_ge_half_inverse_N (p : Parameters) :
    1/(2*(p.N:ℝ))≤CurieWeiss.finiteQ p.N (beta p) := by
  have hN2 : 2≤p.N := Nat.le_of_dvd p.N_pos p.N_even.two_dvd
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hn2 : (2:ℝ)≤(p.N:ℝ) := by exact_mod_cast hN2
  have hnSq : (4:ℝ)≤(p.N:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn2)
      (add_nonneg hn.le (by norm_num : (0:ℝ)≤2))]
  have hinv : 1/(p.N:ℝ)^2≤1/4 :=
    (div_le_iff₀ (sq_pos_of_pos hn)).mpr (by nlinarith only [hnSq])
  have hgap := (CurieWeiss.finiteQ_uniform_bounds p.N p.delta p.N_pos
    p.delta_pos p.delta_le).2.2.2.1
  have hlo := (abs_le.mp hgap).1
  change 1/(2*(p.N:ℝ))≤CurieWeiss.finiteQ p.N (1+p.delta)
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hn)).mpr
  nlinarith only [hlo,hinv,p.delta_pos]

private theorem physical_q_clock_remainder (p : Parameters) :
    |beta p/(p.N:ℝ)-CurieWeiss.finiteQ p.N (beta p)|≤1/(p.N:ℝ)^3 := by
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hgap := (CurieWeiss.finiteQ_uniform_bounds p.N p.delta p.N_pos
    p.delta_pos p.delta_le).2.2.2.1
  have hid : beta p/(p.N:ℝ)-CurieWeiss.finiteQ p.N (beta p) =
      -((p.N:ℝ)*CurieWeiss.finiteQ p.N (beta p)-beta p)/(p.N:ℝ) := by
    field_simp [hn.ne']
    ring
  rw [hid,abs_div,abs_neg,abs_of_pos hn]
  calc
    _ ≤ (1/(p.N:ℝ)^2)/(p.N:ℝ) :=
      div_le_div_of_nonneg_right hgap hn.le
    _ = _ := by field_simp [hn.ne'] <;> ring


private theorem physical_finite_well_qA_barrier :
    ∃ C K0 : ℝ,0<C ∧ 0<K0 ∧ 1≤K0 ∧
      ∀ p : Parameters,K0≤K p →
      ∃ r : ℝ,Real.sqrt p.delta/2≤r ∧ r≤s p ∧ 0<r ∧ r<1 ∧
        CurieWeiss.effectiveTanh p.N (1+p.delta) r=r ∧
        2*p.delta<r^2 ∧
        0≤CurieWeiss.exactPotential p.N (beta p) (s p)-
          CurieWeiss.exactPotential p.N (beta p) r ∧
        CurieWeiss.exactPotential p.N (beta p) (s p)-
          CurieWeiss.exactPotential p.N (beta p) r≤
          12*(CurieWeiss.finiteQ p.N (beta p))^2 ∧
        |CurieWeiss.exactPotential p.N (beta p) r-wellF p-
          CurieWeiss.limitingBarrierDifference (beta p) (s p)-
          CurieWeiss.finiteQ p.N (beta p)*
            (∫ x in (0:ℝ)..s p,CurieWeiss.localTanh (beta p) x*
              (1-CurieWeiss.reducedSlope (beta p) x^2))|≤
          C*(CurieWeiss.finiteQ p.N (beta p))^2 := by
  obtain ⟨C0,K0,hC0,hK0,hK01,hcancel⟩ :=
    physical_finite_well_exact_barrier_cancellation
  refine ⟨4*(C0+1),K0,by positivity,hK0,hK01,?_⟩
  intro p hp
  obtain ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,hshift0,hshift,herr⟩ := hcancel p hp
  refine ⟨r,hrlo,hrs,hr0,hr1,hroot,hr2,hshift0,hshift,?_⟩
  let n : ℝ := p.N
  let q := CurieWeiss.finiteQ p.N (beta p)
  let A := ∫ x in (0:ℝ)..s p,CurieWeiss.localTanh (beta p) x*
    (1-CurieWeiss.reducedSlope (beta p) x^2)
  let W := CurieWeiss.exactPotential p.N (beta p) r-wellF p
  let D := CurieWeiss.limitingBarrierDifference (beta p) (s p)
  let H := Real.log (Real.cosh (beta p*s p))
  let B := CurieWeiss.phaseResidual (beta p) (s p)
  let E := n*W-n*D-H+beta p*B
  let T := W-D-q*A
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hN2 : 2≤p.N := Nat.le_of_dvd p.N_pos p.N_even.two_dvd
  have hn2 : (2:ℝ)≤n := by dsimp only [n];exact_mod_cast hN2
  have hn1 : 1≤n := by linarith only [hn2]
  have hb : 0<beta p := by dsimp only [beta];linarith only [p.delta_pos]
  have hs := (well_characterization p.delta p.delta_pos p.delta_le).1
  have hAi : A=H/beta p-B := physical_A_integral_identity (beta p) (s p) hb.ne' hs.1
  have hA : |A|≤1 := physical_A_integral_abs_le_one (beta p) (s p) hb.le hs.1
  have hAid : H-beta p*B=beta p*A := by
    calc
      _ = beta p*(H/beta p-B) := by field_simp [hb.ne'] <;>ring
      _ = _ := congrArg (fun u : ℝ => beta p*u) hAi.symm
  have hqall := CurieWeiss.finiteQ_uniform_bounds p.N p.delta p.N_pos p.delta_pos p.delta_le
  have hq0 : 0≤q := hqall.1
  have hgap : |n*q-beta p|≤1/n^2 := hqall.2.2.2.1
  have hdiff : |beta p-n*q|≤1/n^2 := by
    rw [abs_sub_comm]
    exact hgap
  have hperturb : |(beta p-n*q)*A|≤1/n^2 := by
    rw [abs_mul]
    have hh := mul_le_mul hdiff hA (abs_nonneg A) (by positivity : 0≤1/n^2)
    simpa only [mul_one] using hh
  have hE : |E|≤C0/n := herr
  have hid : n*T=E+(beta p-n*q)*A := by
    dsimp only [E,T]
    nlinarith only [hAid]
  have hnSq : n≤n^2 := by
    have hh := mul_le_mul_of_nonneg_left hn1 hn.le
    nlinarith only [hh]
  have hinv2 : 1/n^2≤1/n := one_div_le_one_div_of_le hn hnSq
  have hscale : |n*T|≤(C0+1)/n := by
    rw [hid]
    calc
      _ ≤ |E|+|(beta p-n*q)*A| := abs_add_le _ _
      _ ≤ C0/n+1/n^2 := add_le_add hE hperturb
      _ ≤ C0/n+1/n := add_le_add le_rfl hinv2
      _ = _ := by ring
  have hT : |T|≤(C0+1)/n^2 := by
    calc
      _ = |n*T|/n := by
        rw [abs_mul,abs_of_pos hn]
        field_simp [hn.ne'] <;>ring
      _ ≤ ((C0+1)/n)/n := div_le_div_of_nonneg_right hscale hn.le
      _ = _ := by field_simp [hn.ne'] <;>ring
  have hql : 1/(2*n)≤q := physical_q_ge_half_inverse_N p
  have hinv : 1/n≤2*q := by
    have hh := mul_le_mul_of_nonneg_left hql (by norm_num : (0:ℝ)≤2)
    convert hh using 1 <;> field_simp [hn.ne'] <;>ring
  have hsquare : 1/n^2≤4*q^2 := by
    have hh := mul_le_mul hinv hinv (by positivity : 0≤1/n) (mul_nonneg (by norm_num) hq0)
    convert hh using 1 <;> field_simp [hn.ne'] <;>ring
  change |T|≤(4*(C0+1))*q^2
  calc
    _ ≤ (C0+1)/n^2 := hT
    _ = (C0+1)*(1/n^2) := by ring
    _ ≤ (C0+1)*(4*q^2) := mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = _ := by ring


private theorem physical_root_qualified_leading :
    ∃ C K0:ℝ,0<C ∧ 1≤K0 ∧
    ∀ p:Parameters,K0≤K p →
      (∃ r:ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh p.N (1+p.delta) r=r) ∧
      ∀ r:ℝ,0<r → r<1 → CurieWeiss.effectiveTanh p.N (1+p.delta) r=r →
        |CurieWeiss.exactPotential p.N (beta p) r-wellF p-
          (3/40:ℝ)*p.delta^5-(3/2:ℝ)*p.delta/(p.N:ℝ)|≤
          C*(p.delta^6+p.delta^2/(p.N:ℝ)+1/(p.N:ℝ)^2) := by
  obtain ⟨C,Kb,hC,_hKb,hKb1,hbar⟩:=physical_finite_well_leading_barrier
  obtain ⟨Ku,_hKu,hunique⟩:=CurieWeiss.Physical.finite_well_existsUnique
  refine ⟨C,max Kb Ku,hC,hKb1.trans (le_max_left _ _),?_⟩
  intro p hp
  have hpb:Kb≤K p:=(le_max_left _ _).trans hp
  have hpu:Ku≤K p:=(le_max_right _ _).trans hp
  obtain ⟨s,_hslo,_hss,hs0,hs1,hsroot,_hs2,herr⟩:=hbar p hpb
  obtain ⟨_r0,_hr0,huniq⟩:=hunique p hpu
  have hzero(x:ℝ)(hx0:0<x)(hx1:x<1)(hx:CurieWeiss.effectiveTanh p.N (1+p.delta) x=x):
      -CurieWeiss.exactDrift p.N (1+p.delta) x/CurieWeiss.exactAmplitude p.N (1+p.delta) x=0:=by
    rw [CurieWeiss.exact_potential_slope p.N (1+p.delta) x p.N_pos
      (by linarith only [hx0]) hx1.le,hx,sub_self,zero_div]
  refine ⟨⟨s,hs0,hs1,hsroot⟩,?_⟩
  intro r hr0 hr1 hrroot
  have hrs:r=s:=
    (huniq r ⟨hr0,hr1,hzero r hr0 hr1 hrroot⟩).trans
      (huniq s ⟨hs0,hs1,hzero s hs0 hs1 hsroot⟩).symm
  rw [hrs]
  exact herr

private theorem physical_actual_root_M_regimes
    (p:ℕ→Parameters)
    (hdelta:Tendsto (fun n=>(p n).delta) atTop (𝓝 (0:ℝ)))
    (hK:Tendsto (fun n=>K (p n)) atTop atTop) :
    (∀ᶠ n in atTop,∃ r:ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh (p n).N (1+(p n).delta) r=r) ∧
    ∀ r:ℕ→ℝ,
      (∀ᶠ n in atTop,0<r n ∧ r n<1 ∧
        CurieWeiss.effectiveTanh (p n).N (1+(p n).delta) (r n)=r n) →
      (Tendsto (fun n=>((p n).N:ℝ)*(p n).delta^4) atTop atTop →
        Tendsto (fun n=>(CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/
          (p n).delta^5) atTop (𝓝 (3/40:ℝ))) ∧
      (∀ m0:ℝ,0<m0 → Tendsto (fun n=>((p n).N:ℝ)*(p n).delta^4) atTop (𝓝 m0) →
        Tendsto (fun n=>(CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/
          (p n).delta^5) atTop (𝓝 ((3/40:ℝ)+(3/2:ℝ)/m0))) ∧
      (Tendsto (fun n=>((p n).N:ℝ)*(p n).delta^4) atTop (𝓝 (0:ℝ)) →
        Tendsto (fun n=>(CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/
          ((3/2:ℝ)*(p n).delta/((p n).N:ℝ))) atTop (𝓝 (1:ℝ))) := by
  obtain ⟨C,K0,_hC,_hK01,hpoint⟩:=physical_root_qualified_leading
  let d:ℕ→ℝ:=fun n=>(p n).delta
  let N:ℕ→ℝ:=fun n=>(p n).N
  let k:ℕ→ℝ:=fun n=>K (p n)
  let m:ℕ→ℝ:=fun n=>N n*d n^4
  have hd:Tendsto d atTop (𝓝 (0:ℝ)):=hdelta
  have hk:Tendsto k atTop atTop:=hK
  have hdK:Tendsto (fun n=>d n/k n) atTop (𝓝 (0:ℝ)):=hd.div_atTop hk
  have hregime:∀ᶠ n in atTop,K0≤k n:=hk.eventually (eventually_ge_atTop K0)
  refine ⟨hregime.mono (fun n hn=>(hpoint (p n) hn).1),?_⟩
  intro r hr
  let bar:ℕ→ℝ:=fun n=>CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n)
  have hdpos(n:ℕ):0<d n:=(p n).delta_pos
  have hnpos(n:ℕ):0<N n:=Nat.cast_pos.mpr (p n).N_pos
  have hbar:∀ᶠ n in atTop,
      |bar n-(3/40:ℝ)*d n^5-(3/2:ℝ)*d n/N n|≤
        C*(d n^6+d n^2/N n+1/(N n)^2):=by
    filter_upwards [hregime,hr] with n hn hroot
    exact (hpoint (p n) hn).2 (r n) hroot.1 hroot.2.1 hroot.2.2
  have hnormalized:∀ᶠ n in atTop,
      |bar n/d n^5-(3/40:ℝ)-(3/2:ℝ)/m n|≤
        C*(d n+d n/m n+(d n/k n)/m n):=by
    filter_upwards [hbar] with n hn
    have hid:bar n/d n^5-(3/40:ℝ)-(3/2:ℝ)/m n=
        (bar n-(3/40:ℝ)*d n^5-(3/2:ℝ)*d n/N n)/d n^5:=by
      dsimp only [m]
      field_simp [(hdpos n).ne',(hnpos n).ne'] <;>ring
    rw [hid,abs_div,abs_of_pos (pow_pos (hdpos n) 5)]
    calc
      _ ≤ (C*(d n^6+d n^2/N n+1/(N n)^2))/d n^5:=
        div_le_div_of_nonneg_right hn (pow_nonneg (hdpos n).le 5)
      _ = _:=by
        dsimp only [m,k,K,d,N]
        field_simp [(p n).delta_pos.ne',(Nat.cast_pos.mpr (p n).N_pos:(0:ℝ)<(p n).N).ne'] <;>ring
  have hsqueeze (hmajor:Tendsto (fun n=>C*(d n+d n/m n+(d n/k n)/m n)) atTop (𝓝 (0:ℝ))) :
      Tendsto (fun n=>bar n/d n^5-(3/40:ℝ)-(3/2:ℝ)/m n) atTop (𝓝 (0:ℝ)):=by
    apply squeeze_zero_norm' _ hmajor
    exact hnormalized.mono (fun n hn=>by simpa only [Real.norm_eq_abs] using hn)
  refine ⟨?_,?_,?_⟩
  · intro hMinfty
    have hM:Tendsto m atTop atTop:=hMinfty
    have hdM:Tendsto (fun n=>d n/m n) atTop (𝓝 (0:ℝ)):=hd.div_atTop hM
    have hdKM:Tendsto (fun n=>(d n/k n)/m n) atTop (𝓝 (0:ℝ)):=hdK.div_atTop hM
    have hmajor:Tendsto (fun n=>C*(d n+d n/m n+(d n/k n)/m n)) atTop (𝓝 (0:ℝ)):=by
      simpa only [zero_add,mul_zero] using ((hd.add hdM).add hdKM).const_mul C
    have herr:=hsqueeze hmajor
    have hconstM:Tendsto (fun n=>(3/2:ℝ)/m n) atTop (𝓝 (0:ℝ)):=
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>(3/2:ℝ)) atTop (𝓝 (3/2:ℝ))).div_atTop hM
    have hmodel:Tendsto (fun n=>(3/40:ℝ)+(3/2:ℝ)/m n) atTop (𝓝 (3/40:ℝ)):=by
      simpa only [add_zero] using
        (tendsto_const_nhds:Tendsto (fun _:ℕ=>(3/40:ℝ)) atTop (𝓝 (3/40:ℝ))).add hconstM
    have hsum:Tendsto (fun n=>(bar n/d n^5-(3/40:ℝ)-(3/2:ℝ)/m n)+
        ((3/40:ℝ)+(3/2:ℝ)/m n)) atTop (𝓝 (3/40:ℝ)):=by
      simpa only [zero_add] using herr.add hmodel
    exact hsum.congr' (Filter.Eventually.of_forall (fun n=>by ring))
  · intro m0 hm0 hMfinite
    have hM:Tendsto m atTop (𝓝 m0):=hMfinite
    have hdM:Tendsto (fun n=>d n/m n) atTop (𝓝 (0:ℝ)):=by
      have hh : Tendsto (d / m) atTop (𝓝 (0:ℝ)) := by
        simpa only [zero_div] using hd.div hM hm0.ne'
      exact hh.congr' (Filter.Eventually.of_forall (fun n => by
        simp only [Pi.div_apply]))
    have hdKM:Tendsto (fun n=>(d n/k n)/m n) atTop (𝓝 (0:ℝ)):=by
      have hh : Tendsto ((fun n => d n/k n) / m) atTop (𝓝 (0:ℝ)) := by
        simpa only [zero_div] using hdK.div hM hm0.ne'
      exact hh.congr' (Filter.Eventually.of_forall (fun n => by
        simp only [Pi.div_apply]))
    have hmajor:Tendsto (fun n=>C*(d n+d n/m n+(d n/k n)/m n)) atTop (𝓝 (0:ℝ)):=by
      simpa only [zero_add,mul_zero] using ((hd.add hdM).add hdKM).const_mul C
    have herr:=hsqueeze hmajor
    have hconstM:Tendsto (fun n=>(3/2:ℝ)/m n) atTop (𝓝 ((3/2:ℝ)/m0)):=
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>(3/2:ℝ)) atTop (𝓝 (3/2:ℝ))).div hM hm0.ne'
    have hmodel:Tendsto (fun n=>(3/40:ℝ)+(3/2:ℝ)/m n)
        atTop (𝓝 ((3/40:ℝ)+(3/2:ℝ)/m0)):=
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>(3/40:ℝ)) atTop (𝓝 (3/40:ℝ))).add hconstM
    have hsum:=herr.add hmodel
    have hlim:Tendsto (fun n=>(bar n/d n^5-(3/40:ℝ)-(3/2:ℝ)/m n)+
        ((3/40:ℝ)+(3/2:ℝ)/m n)) atTop (𝓝 ((3/40:ℝ)+(3/2:ℝ)/m0)):=by
      simpa only [zero_add] using hsum
    exact hlim.congr' (Filter.Eventually.of_forall (fun n=>by ring))
  · intro hMzero
    have hM:Tendsto m atTop (𝓝 (0:ℝ)):=hMzero
    have hsmall:∀ᶠ n in atTop,
        |bar n/((3/2:ℝ)*d n/N n)-1-(1/20:ℝ)*m n|≤
          ((2/3:ℝ)*C)*(d n*m n+d n+d n/k n):=by
      filter_upwards [hbar] with n hn
      have hden:0<(3/2:ℝ)*d n/N n:=
        div_pos (mul_pos (by norm_num) (hdpos n)) (hnpos n)
      have hid:bar n/((3/2:ℝ)*d n/N n)-1-(1/20:ℝ)*m n=
          (bar n-(3/40:ℝ)*d n^5-(3/2:ℝ)*d n/N n)/((3/2:ℝ)*d n/N n):=by
        dsimp only [m]
        field_simp [(hdpos n).ne',(hnpos n).ne'] <;>ring
      rw [hid,abs_div,abs_of_pos hden]
      calc
        _ ≤ (C*(d n^6+d n^2/N n+1/(N n)^2))/((3/2:ℝ)*d n/N n):=
          div_le_div_of_nonneg_right hn hden.le
        _ = _:=by
          dsimp only [m,k,K,d,N]
          field_simp [(p n).delta_pos.ne',(Nat.cast_pos.mpr (p n).N_pos:(0:ℝ)<(p n).N).ne'] <;>ring
    have hmajor:Tendsto (fun n=>((2/3:ℝ)*C)*(d n*m n+d n+d n/k n)) atTop (𝓝 (0:ℝ)):=by
      simpa only [mul_zero,zero_add] using (((hd.mul hM).add hd).add hdK).const_mul ((2/3:ℝ)*C)
    have herr:Tendsto (fun n=>bar n/((3/2:ℝ)*d n/N n)-1-(1/20:ℝ)*m n) atTop (𝓝 (0:ℝ)):=by
      apply squeeze_zero_norm' _ hmajor
      exact hsmall.mono (fun n hn=>by simpa only [Real.norm_eq_abs] using hn)
    have hmodel:Tendsto (fun n=>1+(1/20:ℝ)*m n) atTop (𝓝 (1:ℝ)):=by
      simpa only [mul_zero,add_zero] using
        (tendsto_const_nhds:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 (1:ℝ))).add (hM.const_mul (1/20:ℝ))
    have hsum:Tendsto (fun n=>(bar n/((3/2:ℝ)*d n/N n)-1-(1/20:ℝ)*m n)+
        (1+(1/20:ℝ)*m n)) atTop (𝓝 (1:ℝ)):=by
      simpa only [zero_add] using herr.add hmodel
    exact hsum.congr' (Filter.Eventually.of_forall (fun n=>by ring))


private theorem physical_actual_root_relative_error :
    ∃ A K0:ℝ,0<A ∧ 1≤K0 ∧
    ∀ p:Parameters,K0≤K p →
      (∃ r:ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh p.N (1+p.delta) r=r) ∧
      ∀ r:ℝ,0<r → r<1 → CurieWeiss.effectiveTanh p.N (1+p.delta) r=r →
        |(CurieWeiss.exactPotential p.N (beta p) r-wellF p)/
          ((3/40:ℝ)*p.delta^5+(3/2:ℝ)*p.delta/(p.N:ℝ))-1|≤
          A*(p.delta+1/((p.N:ℝ)*p.delta)) := by
  obtain ⟨C,K0,hC,hK0,hpoint⟩:=physical_root_qualified_leading
  refine ⟨20*C,K0,by positivity,hK0,?_⟩
  intro p hp
  refine ⟨(hpoint p hp).1,?_⟩
  intro r hr0 hr1 hrroot
  let n:ℝ:=p.N
  let d:ℝ:=p.delta
  let D:ℝ:=CurieWeiss.exactPotential p.N (beta p) r-wellF p
  let P:ℝ:=(3/40:ℝ)*d^5+(3/2:ℝ)*d/n
  let T:ℝ:=d+1/(n*d)
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hd:0<d:=p.delta_pos
  have hP:0<P:=by dsimp only [P];positivity
  have hP1:(3/40:ℝ)*d^5≤P:=by
    dsimp only [P]
    exact le_add_of_nonneg_right (by positivity)
  have hP2:(3/2:ℝ)*d/n≤P:=by
    dsimp only [P]
    exact le_add_of_nonneg_left (by positivity)
  have h1:d^6≤(40/3:ℝ)*d*P:=by
    have hm:=mul_le_mul_of_nonneg_left hP1 (by positivity:0≤(40/3:ℝ)*d)
    nlinarith only [hm]
  have h2:d^2/n≤(2/3:ℝ)*d*P:=by
    have hm:=mul_le_mul_of_nonneg_left hP2 (by positivity:0≤(2/3:ℝ)*d)
    calc
      _ = ((2/3:ℝ)*d)*((3/2:ℝ)*d/n) := by ring
      _ ≤ _ := hm
  have h3:1/n^2≤(2/3:ℝ)*(1/(n*d))*P:=by
    have hm:=mul_le_mul_of_nonneg_left hP2 (by positivity:0≤(2/3:ℝ)*(1/(n*d)))
    have heq:((2/3:ℝ)*(1/(n*d)))*((3/2:ℝ)*d/n)=1/n^2:=by
      field_simp [hn.ne',hd.ne'] <;>ring
    rw [heq] at hm
    exact hm
  have hnon1:0≤d*P:=mul_nonneg hd.le hP.le
  have hnon2:0≤(1/(n*d))*P:=by positivity
  have hcost:d^6+d^2/n+1/n^2≤20*T*P:=by
    dsimp only [T]
    nlinarith only [h1,h2,h3,hnon1,hnon2]
  have hactual:|D-P|≤C*(d^6+d^2/n+1/n^2):=by
    have heq:D-P=D-(3/40:ℝ)*d^5-(3/2:ℝ)*d/n:=by dsimp only [P];ring
    rw [heq]
    exact (hpoint p hp).2 r hr0 hr1 hrroot
  have hidentity:D/P-1=(D-P)/P:=by field_simp [hP.ne'] <;>ring
  change |D/P-1|≤(20*C)*T
  rw [hidentity,abs_div,abs_of_pos hP]
  apply (div_le_iff₀ hP).2
  calc
    _ ≤ C*(d^6+d^2/n+1/n^2):=hactual
    _ ≤ C*(20*T*P):=mul_le_mul_of_nonneg_left hcost hC.le
    _ = _:=by ring


-- IMPLEMENTATION_BODY_END
end
end
end CurieWeiss.Hybrid
