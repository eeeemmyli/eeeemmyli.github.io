module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenEventualLowerBounds
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN

public theorem result :
  ∀ (p : ℕ → Parameters) (i : ∀ n, Initial (p n)),
  Tendsto (fun n => (p n).delta) atTop (𝓝 (0 : ℝ)) →
  Tendsto (fun n => K (p n)) atTop atTop →
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop,
      -ε ≤ Real.log (GJ (p n) (i n) / GD (p n) (i n)) ∧
      1 - ε ≤ GJ (p n) (i n) / GD (p n) (i n) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hjoint⟩ := CurieWeiss.Hybrid.hybrid_joint_green_comparison
  intro p i hd hK ε hε
  let A : ℝ := C*(1+1/c)
  have hinv : Tendsto (fun n => 1/K (p n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp hK)
  have hsmall : Tendsto (fun n => 6*(p n).delta^4+A*(1/K (p n))) atTop (𝓝 (0:ℝ)) := by
    have hh : Tendsto (fun n => 6*(p n).delta^4+A*(1/K (p n))) atTop
        (𝓝 ((6:ℝ)*(0:ℝ)^4+A*0)) := ((hd.pow 4).const_mul 6).add (hinv.const_mul A)
    have hz : (6:ℝ)*(0:ℝ)^4+A*0=0 := by norm_num
    rw [hz] at hh
    exact hh
  filter_upwards [hK.eventually (eventually_ge_atTop K0),hsmall.eventually (gt_mem_nhds hε)] with n hn he
  let q := p n
  have hpos := hjoint q (i n) hn
  have hR : 0<GJ q (i n)/GD q (i n) := div_pos hpos.1 hpos.2.1
  have hδ1 : q.delta≤1 := q.delta_le.trans (by norm_num)
  have hδ2 : q.delta^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ q.delta_pos.le hδ1 2
  have hN : 0<(q.N:ℝ) := Nat.cast_pos.mpr q.N_pos
  have hκ : 0<K q := mul_pos hN (sq_pos_of_pos q.delta_pos)
  have hKn : K q≤(q.N:ℝ) := by
    simpa only [K,mul_one] using mul_le_mul_of_nonneg_left hδ2 hN.le
  have hInv : 1/(q.N:ℝ)≤1/K q := one_div_le_one_div_of_le hκ hKn
  have hExp : Real.exp (-c*K q)≤(1/c)*(1/K q) := by
    have hck : 0<c*K q := mul_pos hc hκ
    have hh : c*K q≤Real.exp (c*K q) := by linarith only [Real.add_one_le_exp (c*K q)]
    have hi := one_div_le_one_div_of_le hck hh
    calc
      _ = 1/Real.exp (c*K q) := by rw [neg_mul,Real.exp_neg,one_div]
      _ ≤ 1/(c*K q) := hi
      _ = _ := by rw [one_div_mul_one_div]
  have hcost : C*(1/(q.N:ℝ)+Real.exp (-c*K q))≤A*(1/K q) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hInv hExp) hC.le
    dsimp only [A]
    nlinarith only [hh]
  have hs := (well_characterization q.delta q.delta_pos q.delta_le).1
  have hD : 0≤CurieWeiss.limitingBarrierDifference (beta q) (s q) := by
    unfold CurieWeiss.limitingBarrierDifference
    apply intervalIntegral.integral_nonneg hs.1.1.le
    intro x hx
    have hh := CurieWeiss.thermodynamicSlope_nonpos_below_root q.delta (s q) x hs.1 hs.2 hx
    exact CurieWeiss.sub_tanh_nonneg _ (neg_nonneg.mpr hh)
  have hND := mul_nonneg hN.le hD
  have hB := CurieWeiss.phaseResidual_uniform_bound q.delta (s q) q.delta_pos q.delta_le hs.1 hs.2
  have hβ0 : 0≤beta q := by dsimp only [beta];linarith only [q.delta_pos]
  have hβ2 : beta q≤2 := by dsimp only [beta];linarith only [q.delta_le]
  have hB' : 0≤CurieWeiss.phaseResidual (beta q) (s q) ∧
      CurieWeiss.phaseResidual (beta q) (s q)≤3*q.delta^4 := hB
  have hβB : beta q*CurieWeiss.phaseResidual (beta q) (s q)≤6*q.delta^4 := by
    have hh := mul_le_mul hβ2 hB'.2 hB'.1 (by norm_num : (0:ℝ)≤2)
    nlinarith only [hh]
  have hlow := (abs_le.mp hpos.2.2.2).1
  have hlog : -ε≤Real.log (GJ q (i n)/GD q (i n)) := by
    change 6*q.delta^4+A*(1/K q)<ε at he
    linarith only [hlow,hND,hβB,hcost,he]
  refine ⟨hlog,?_⟩
  have heXP := Real.add_one_le_exp (Real.log (GJ q (i n)/GD q (i n)))
  rw [Real.exp_log hR] at heXP
  linarith only [heXP,hlog]
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenEventualLowerBounds
