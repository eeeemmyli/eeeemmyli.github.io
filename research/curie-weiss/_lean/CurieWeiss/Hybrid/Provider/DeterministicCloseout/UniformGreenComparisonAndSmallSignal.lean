module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.UniformGreenComparisonAndSmallSignal
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN

public theorem result :
  ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
  (∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
    0 < GJ p i ∧ 0 < GD p i ∧
    |Real.log (GJ p i / GD p i) -
      (p.N : ℝ) * (wellU p - wellF p)| ≤
      C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ∧
    |Real.log (GJ p i / GD p i) -
      (p.N : ℝ) * CurieWeiss.limitingBarrierDifference (beta p) (s p) +
      beta p * CurieWeiss.phaseResidual (beta p) (s p)| ≤
      C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ∧
    |Real.log (GJ p i / GD p i) - (3 / 40 : ℝ) * L p +
      (27 / 200 : ℝ) * p.delta * L p + (3 / 8 : ℝ) * p.delta ^ 4| ≤
      C * (p.delta ^ 2 * L p + p.delta ^ 5 +
        1 / (p.N : ℝ) + Real.exp (-c * K p))) ∧
  (∀ δ s : ℝ, 0 < δ → δ ≤ 1 / 100 → s ∈ Ioo (0 : ℝ) 1 →
    Real.artanh s = (1 + δ) * s →
    |CurieWeiss.limitingBarrierDifference (1 + δ) s -
      (3 / 40 : ℝ) * δ ^ 5 + (27 / 200 : ℝ) * δ ^ 6| ≤ C * δ ^ 7 ∧
    |CurieWeiss.phaseResidual (1 + δ) s - (3 / 8 : ℝ) * δ ^ 4| ≤ C * δ ^ 5) ∧
  ∀ (p : ℕ → Parameters) (i : ∀ n, Initial (p n)),
    Tendsto (fun n => (p n).delta) atTop (𝓝 (0 : ℝ)) →
    Tendsto (fun n => K (p n)) atTop atTop →
    (Tendsto (fun n => (1 / ((p n).N : ℝ) + Real.exp (-c * K (p n))) /
        L (p n)) atTop (𝓝 (0 : ℝ)) →
      Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n)) /
          L (p n)) atTop (𝓝 (3 / 40 : ℝ)) ∧
      (Tendsto (fun n => L (p n)) atTop (𝓝 (0 : ℝ)) →
        Tendsto (fun n => (GJ (p n) (i n) / GD (p n) (i n) - 1) /
          L (p n)) atTop (𝓝 (3 / 40 : ℝ)))) ∧
    (Tendsto (fun n => K (p n) * L (p n)) atTop atTop →
      Tendsto (fun n => (1 / ((p n).N : ℝ) + Real.exp (-c * K (p n))) /
        L (p n)) atTop (𝓝 (0 : ℝ))) := by
  obtain ⟨Cj,cj,Kj,hCj,hcj,hKj,HJ⟩ := CurieWeiss.Hybrid.hybrid_joint_green_comparison
  obtain ⟨Cr,cr,Kr,hCr,hcr,hKr,HR⟩ := CurieWeiss.Hybrid.hybrid_refined_green_log
  obtain ⟨Cd,hCd,HD⟩ := CurieWeiss.Hybrid.hybrid_limiting_barrier_delta_two_terms
  obtain ⟨Cb,hCb,HB⟩ := CurieWeiss.Hybrid.hybrid_phase_residual_uniform_leading
  obtain ⟨css,hcss,HSS⟩ := CurieWeiss.Hybrid.hybrid_small_signal_green
  let C : ℝ := Cj+Cr+Cd+Cb+1
  let c : ℝ := min cj (min cr css)
  let K0 : ℝ := max Kj Kr
  have hC : 0<C := by dsimp only [C];positivity
  have hc : 0<c := lt_min hcj (lt_min hcr hcss)
  have hcj' : c≤cj := min_le_left _ _
  have hcr' : c≤cr := (min_le_right _ _).trans (min_le_left _ _)
  have hcss' : c≤css := (min_le_right _ _).trans (min_le_right _ _)
  have hCCj : Cj≤C := by dsimp only [C];linarith only [hCr,hCd,hCb]
  have hCCr : Cr≤C := by dsimp only [C];linarith only [hCj,hCd,hCb]
  have hCCd : Cd≤C := by dsimp only [C];linarith only [hCj,hCr,hCb]
  have hCCb : Cb≤C := by dsimp only [C];linarith only [hCj,hCr,hCd]
  have hkpos (p:Parameters) : 0<K p :=
    mul_pos (Nat.cast_pos.mpr p.N_pos) (sq_pos_of_pos p.delta_pos)
  have hlpos (p:Parameters) : 0<L p :=
    mul_pos (Nat.cast_pos.mpr p.N_pos) (pow_pos p.delta_pos 5)
  have hExp (p:Parameters) (a:ℝ) (ha:c≤a) :
      Real.exp (-a*K p)≤Real.exp (-c*K p) := by
    apply Real.exp_le_exp.mpr
    have hm:=mul_le_mul_of_nonneg_right ha (hkpos p).le
    linarith only [hm]
  have hJcost (p:Parameters) :
      Cj*(1/(p.N:ℝ)+Real.exp (-cj*K p))≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
    exact mul_le_mul hCCj (add_le_add le_rfl (hExp p cj hcj'))
      (by positivity) hC.le
  refine ⟨C,c,K0,hC,hc,hKj.trans (le_max_left _ _),?_,?_,?_⟩
  · intro p i hp
    have hLp := hlpos p
    have hδp := p.delta_pos
    have hj:=HJ p i ((le_max_left Kj Kr).trans hp)
    have hr:=HR p i ((le_max_right Kj Kr).trans hp)
    refine ⟨hj.1,hj.2.1,hj.2.2.1.trans (hJcost p),hj.2.2.2.trans (hJcost p),?_⟩
    apply hr.trans
    exact mul_le_mul hCCr (add_le_add le_rfl (hExp p cr hcr')) (by positivity) hC.le
  · intro δ s hδ hδ0 hs hroot
    exact ⟨(HD δ s hδ hδ0 hs hroot).trans
      (mul_le_mul_of_nonneg_right hCCd (pow_nonneg hδ.le 7)),
      (HB δ s hδ hδ0 hs hroot).trans
      (mul_le_mul_of_nonneg_right hCCb (pow_nonneg hδ.le 5))⟩
  · intro p i hd hK
    have hdK : Tendsto (fun n=>(p n).delta/K (p n)) atTop (𝓝 (0:ℝ)) := hd.div_atTop hK
    have hnorm (q:Parameters) (j:Initial q) (hq:K0≤K q) :
        |Real.log (GJ q j/GD q j)/L q-(3/40:ℝ)| ≤
        C*((1/(q.N:ℝ)+Real.exp (-c*K q))/L q)+42*q.delta+6*(q.delta/K q) := by
      let Z := Real.log (GJ q j/GD q j)
      let D := CurieWeiss.limitingBarrierDifference (beta q) (s q)
      let B := CurieWeiss.phaseResidual (beta q) (s q)
      have hn : 0<(q.N:ℝ) := Nat.cast_pos.mpr q.N_pos
      have hL:=hlpos q
      have hs := (well_characterization q.delta q.delta_pos q.delta_le).1
      have hj := (HJ q j ((le_max_left Kj Kr).trans hq)).2.2.2
      have he : |Z-(q.N:ℝ)*D+beta q*B|≤C*(1/(q.N:ℝ)+Real.exp (-c*K q)) := hj.trans (hJcost q)
      have hD : |D-(3/40:ℝ)*q.delta^5|≤42*q.delta^6 :=
        CurieWeiss.limitingBarrier_uniform_leading q.delta (s q) q.delta_pos q.delta_le hs.1 hs.2
      have hB : 0≤B ∧ B≤3*q.delta^4 :=
        CurieWeiss.phaseResidual_uniform_bound q.delta (s q) q.delta_pos q.delta_le hs.1 hs.2
      have hβ0 : 0≤beta q := by dsimp only [beta];linarith only [q.delta_pos]
      have hβ2 : beta q≤2 := by dsimp only [beta];linarith only [q.delta_le]
      have hβB0 : 0≤beta q*B := mul_nonneg hβ0 hB.1
      have hβB : beta q*B≤6*q.delta^4 := by
        have hh:=mul_le_mul hβ2 hB.2 hB.1 (by norm_num : (0:ℝ)≤2)
        nlinarith only [hh]
      have hcenter : |(q.N:ℝ)*D-(3/40:ℝ)*L q|/L q≤42*q.delta := by
        have hraw : |(q.N:ℝ)*D-(3/40:ℝ)*L q|≤(q.N:ℝ)*(42*q.delta^6) := by
          have hh:=mul_le_mul_of_nonneg_left hD hn.le
          have hh' : |(q.N:ℝ)*(D-(3/40:ℝ)*q.delta^5)|≤(q.N:ℝ)*(42*q.delta^6) := by
            simpa only [abs_mul,abs_of_pos hn] using hh
          convert hh' using 1 <;> dsimp only [L] <;> congr 1 <;> ring
        calc
          _ ≤ ((q.N:ℝ)*(42*q.delta^6))/L q := div_le_div_of_nonneg_right hraw hL.le
          _ = _ := by dsimp only [L];field_simp [hn.ne',q.delta_pos.ne'] <;> ring
      have hBcost : |beta q*B|/L q≤6*(q.delta/K q) := by
        rw [abs_of_nonneg hβB0]
        calc
          _ ≤ (6*q.delta^4)/L q := div_le_div_of_nonneg_right hβB hL.le
          _ = _ := by dsimp only [L,K];field_simp [hn.ne',q.delta_pos.ne'] <;> ring
      have hid : Z/L q-(3/40:ℝ)=
          ((Z-(q.N:ℝ)*D+beta q*B)+((q.N:ℝ)*D-(3/40:ℝ)*L q)-beta q*B)/L q := by
        field_simp [hL.ne'];ring
      change |Z/L q-(3/40:ℝ)|≤_
      rw [hid,abs_div,abs_of_pos hL]
      calc
        _ ≤ (|Z-(q.N:ℝ)*D+beta q*B|+|(q.N:ℝ)*D-(3/40:ℝ)*L q|+|beta q*B|)/L q :=
          div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hL.le
        _ = |Z-(q.N:ℝ)*D+beta q*B|/L q+
            |(q.N:ℝ)*D-(3/40:ℝ)*L q|/L q+|beta q*B|/L q := by ring
        _ ≤ (C*(1/(q.N:ℝ)+Real.exp (-c*K q)))/L q+42*q.delta+6*(q.delta/K q) :=
          add_le_add (add_le_add (div_le_div_of_nonneg_right he hL.le) hcenter) hBcost
        _ = _ := by ring
    refine ⟨?_,?_⟩
    · intro hE
      have hmajor : Tendsto (fun n=>C*((1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n))+
          42*(p n).delta+6*((p n).delta/K (p n))) atTop (𝓝 (0:ℝ)) := by
        simpa only [mul_zero,zero_add] using ((hE.const_mul C).add (hd.const_mul 42)).add (hdK.const_mul 6)
      have herr : Tendsto (fun n=>Real.log (GJ (p n) (i n)/GD (p n) (i n))/L (p n)-(3/40:ℝ))
          atTop (𝓝 (0:ℝ)) := by
        apply squeeze_zero_norm' _ hmajor
        filter_upwards [hK.eventually (eventually_ge_atTop K0)] with n hn
        simpa only [Real.norm_eq_abs] using hnorm (p n) (i n) hn
      have hlog : Tendsto (fun n=>Real.log (GJ (p n) (i n)/GD (p n) (i n))/L (p n)) atTop (𝓝 (3/40:ℝ)) := by
        have hh:=herr.add_const (3/40:ℝ)
        simpa only [sub_add_cancel,zero_add] using hh
      refine ⟨hlog,?_⟩
      intro hL0
      have hEss : Tendsto (fun n=>(1/((p n).N:ℝ)+Real.exp (-css*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ)) := by
        apply squeeze_zero' _ _ hE
        · exact Filter.Eventually.of_forall (fun n=>div_nonneg (by positivity) (hlpos (p n)).le)
        · exact Filter.Eventually.of_forall (fun n=>div_le_div_of_nonneg_right
            (add_le_add le_rfl (hExp (p n) css hcss')) (hlpos (p n)).le)
      exact (HSS p i hd hK hL0 hEss).2
    · intro hKL
      have hInv : Tendsto (fun n=>1/(K (p n)*L (p n))) atTop (𝓝 (0:ℝ)) := by
        simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hKL
      have hmajor : Tendsto (fun n=>(1+1/c)*(1/(K (p n)*L (p n)))) atTop (𝓝 (0:ℝ)) := by
        simpa only [mul_zero] using hInv.const_mul (1+1/c)
      apply squeeze_zero' _ _ hmajor
      · exact Filter.Eventually.of_forall (fun n=>div_nonneg (by positivity) (hlpos (p n)).le)
      · apply Filter.Eventually.of_forall
        intro n
        let q:=p n
        have hn : 0<(q.N:ℝ) := Nat.cast_pos.mpr q.N_pos
        have hd1 : q.delta≤1 := q.delta_le.trans (by norm_num)
        have hd2 : q.delta^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ q.delta_pos.le hd1 2
        have hKn : K q≤(q.N:ℝ) := by simpa only [K,mul_one] using mul_le_mul_of_nonneg_left hd2 hn.le
        have hInvN:=one_div_le_one_div_of_le (hkpos q) hKn
        have hck : 0<c*K q := mul_pos hc (hkpos q)
        have hh : c*K q≤Real.exp (c*K q) := by linarith only [Real.add_one_le_exp (c*K q)]
        have hx:=one_div_le_one_div_of_le hck hh
        have hExpo : Real.exp (-c*K q)≤(1/c)*(1/K q) := by
          calc
            _ = 1/Real.exp (c*K q) := by rw [neg_mul,Real.exp_neg,one_div]
            _ ≤ 1/(c*K q) := hx
            _ = _ := by rw [one_div_mul_one_div]
        calc
          _ ≤ (1/K q+(1/c)*(1/K q))/L q :=
            div_le_div_of_nonneg_right (add_le_add hInvN hExpo) (hlpos q).le
          _ = _ := by
            change (1/K q+(1/c)*(1/K q))/L q=(1+1/c)*(1/(K q*L q))
            field_simp [(hkpos q).ne',(hlpos q).ne',hc.ne'] <;> ring

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.UniformGreenComparisonAndSmallSignal
