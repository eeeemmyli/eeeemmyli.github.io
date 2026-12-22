module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedDyadicTelescoping

/-! Actual strict-stopped time Riemann sums. No auxiliary drift model is
introduced. The profile H is genuinely continuous before applying the strict
stopping mask, and stopping may be infinite. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualTimePrimitive (H : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),H (Real.toNNReal r),
    ((intervalIntegral.differentiable_integral_of_continuous
      (H.continuous.comp continuous_real_toNNReal)).continuous.comp NNReal.continuous_coe)⟩

private theorem actualTimePrimitive_increment (H : C(ℝ≥0,ℝ)) (s t : ℝ≥0) :
    actualTimePrimitive H t-actualTimePrimitive H s=
      ∫ r in (s:ℝ)..(t:ℝ),H (Real.toNNReal r) := by
  have hc : Continuous (fun r : ℝ => H (Real.toNNReal r)) :=
    H.continuous.comp continuous_real_toNNReal
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (μ := volume) (0:ℝ) (s:ℝ))
    (hc.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
  change (∫ r in (0:ℝ)..(t:ℝ),_)-(∫ r in (0:ℝ)..(s:ℝ),_)=_
  linarith [hi]

private theorem actualTimePrimitive_uniform_cell_cost (H : C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ s t : ℝ≥0,s≤t → t≤T → (t:ℝ)-(s:ℝ)<δ →
      |H s*((t:ℝ)-(s:ℝ))-(actualTimePrimitive H t-actualTimePrimitive H s)|≤
        ε*((t:ℝ)-(s:ℝ)) := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (H.continuous.comp (continuous_subtype_val : Continuous (fun r : Icc (0:ℝ≥0) T => r.val)))
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t hst ht hmesh
  have hc : Continuous (fun r : ℝ => H (Real.toNNReal r)) :=
    H.continuous.comp continuous_real_toNNReal
  have he : H s*((t:ℝ)-(s:ℝ))-(actualTimePrimitive H t-actualTimePrimitive H s)=
      ∫ r in (s:ℝ)..(t:ℝ),H s-H (Real.toNNReal r) := by
    rw [actualTimePrimitive_increment,intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
      (hc.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ)),intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [he]
  have hst' : (s:ℝ)≤(t:ℝ) := by exact_mod_cast hst
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s:ℝ)) (b := (t:ℝ))
    (f := fun r : ℝ => H s-H (Real.toNNReal r)) (C := ε) (by
      intro r hr
      rw [uIoc_of_le hst'] at hr
      have hrs : s≤Real.toNNReal r := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.1.le
      have hrt : Real.toNNReal r≤t := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      have hsT := hst.trans ht
      have hrT := hrt.trans ht
      have hd : dist (⟨s,zero_le,hsT⟩ : Icc (0:ℝ≥0) T)
          ⟨Real.toNNReal r,zero_le,hrT⟩<δ := by
        change |(s:ℝ)-(Real.toNNReal r:ℝ)|<δ
        have hsr : (s:ℝ)≤(Real.toNNReal r:ℝ) := by exact_mod_cast hrs
        have hrt' : (Real.toNNReal r:ℝ)≤(t:ℝ) := by exact_mod_cast hrt
        rw [abs_of_nonpos (sub_nonpos.mpr hsr)]
        linarith
      have HH := hmod hd
      change dist (H s) (H (Real.toNNReal r))<ε at HH
      simpa only [Real.dist_eq,Real.norm_eq_abs] using HH.le)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst')] using hi

private theorem actual_stopped_time_error_tendsto_zero (H : C(ℝ≥0,ℝ)) (T : ℝ≥0) (τ : ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
      H (dyadicLeft T n i).val*(dyadicStepWidth T n:ℝ)-
      (actualTimePrimitive H ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       actualTimePrimitive H (dyadicLeft T n i).val) else 0) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/((T:ℝ)+1)
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hcell⟩ := actualTimePrimitive_uniform_cell_cost H T η hη
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero]
  have hlen (i : Fin (2^n)) :
      (((dyadicLeft T n i).val+dyadicStepWidth T n:ℝ≥0):ℝ)-((dyadicLeft T n i).val:ℝ)=
      (dyadicStepWidth T n:ℝ) := by simp only [NNReal.coe_add,add_sub_cancel_left]
  have hb : |∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
      H (dyadicLeft T n i).val*(dyadicStepWidth T n:ℝ)-
      (actualTimePrimitive H ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       actualTimePrimitive H (dyadicLeft T n i).val) else 0|≤η*(T:ℝ) := by
    calc
      _ ≤ ∑ i : Fin (2^n),|if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
        H (dyadicLeft T n i).val*(dyadicStepWidth T n:ℝ)-
        (actualTimePrimitive H ((dyadicLeft T n i).val+dyadicStepWidth T n)-
         actualTimePrimitive H (dyadicLeft T n i).val) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2^n),η*(dyadicStepWidth T n:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · have HH := hcell (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n)
            (le_add_of_nonneg_right zero_le) (actual_dyadic_right_endpoint_le T n i)
            (by rw [hlen]; exact hn)
          simpa only [hlen] using HH
        · simp only [abs_zero]
          positivity
      _ = η*(T:ℝ) := by
        have htotal : (((2^n:ℕ):ℝ)*(dyadicStepWidth T n:ℝ))=(T:ℝ) := by
          exact_mod_cast actual_dyadic_clock_total T n
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [←htotal]
        ring
  apply hb.trans_lt
  dsimp [η]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<(T:ℝ)+1)]
  nlinarith

private theorem actual_stopped_time_riemann_tendsto (H : C(ℝ≥0,ℝ)) (T : ℝ≥0) (τ : ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
      H (dyadicLeft T n i).val*(dyadicStepWidth T n:ℝ) else 0)
      atTop (𝓝 (∫ r in (0:ℝ)..(boundedStopClock τ T:ℝ),H (Real.toNNReal r))) := by
  have he := actual_stopped_time_error_tendsto_zero H T τ
  have hj := actual_stopped_dyadic_increment_tendsto (actualTimePrimitive H) T τ
  have ht := he.add hj
  have hzero : actualTimePrimitive H 0=0 := by
    simp only [actualTimePrimitive,ContinuousMap.coe_mk,NNReal.coe_zero,intervalIntegral.integral_same]
  rw [hzero,sub_zero,zero_add] at ht
  convert ht using 1
  · funext n
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  · rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
