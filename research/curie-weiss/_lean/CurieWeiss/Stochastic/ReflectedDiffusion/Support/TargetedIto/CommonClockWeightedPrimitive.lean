module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericDyadicBV
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                           
                                                                            
                                                      
private theorem bounded_source_clock_increment_le
    (θ : ℝ≥0∞) (s t : ℝ≥0) (hst : s≤t) :
    (boundedClock θ t:ℝ)-(boundedClock θ s:ℝ)≤(t:ℝ)-(s:ℝ) := by
  by_cases htop : θ=∞
  · subst θ
    simp only [show boundedClock ∞ t=t from boundedStopClock_top t,
      show boundedClock ∞ s=s from boundedStopClock_top s,le_refl]
  · let q := θ.toNNReal
    have hq : (q:ℝ≥0∞)=θ := ENNReal.coe_toNNReal htop
    have hclk (r : ℝ≥0) : boundedClock θ r=min r q := by
      change boundedStopClock θ r=min r q
      rw [←hq,boundedStopClock_of_coe]
    rw [hclk,hclk]
    by_cases hqs : q≤s
    · rw [min_eq_right hqs,min_eq_right (hqs.trans hst)]
      simpa only [sub_self] using (sub_nonneg.mpr (show (s:ℝ)≤(t:ℝ) by exact_mod_cast hst))
    · have hsq : s≤q := (lt_of_not_ge hqs).le
      rw [min_eq_left hsq]
      have hmin : (min t q:ℝ)≤(t:ℝ) := by exact_mod_cast min_le_left t q
      rw [NNReal.coe_min]
      linarith

private def sourceWeightedClockPrimitiveSum (H G : ContinuousPath)
    (θ : ℝ≥0∞) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n),H (boundedClock θ (dyadicLeft T n k).val)*
    (actualTimePrimitive G (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
      actualTimePrimitive G (boundedClock θ (dyadicLeft T n k).val))

private theorem weighted_time_primitive_uniform_cell_cost
    (H G : ContinuousPath) (T : ℝ≥0) (B : ℝ) (hB : 0≤B)
    (hGB : ∀ q : ℝ≥0,|G q|≤B) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ s t : ℝ≥0,s≤t → t≤T → (t:ℝ)-(s:ℝ)<δ →
      |H s*(actualTimePrimitive G t-actualTimePrimitive G s)-
        (actualTimePrimitive (H*G) t-actualTimePrimitive (H*G) s)|≤
          ε*B*((t:ℝ)-(s:ℝ)) := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (H.continuous.comp (continuous_subtype_val : Continuous (fun q : Icc (0:ℝ≥0) T => q.val)))
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,fun s t hst ht hmesh => ?_⟩
  have hcG : Continuous (fun r : ℝ => G (Real.toNNReal r)) := G.continuous.comp continuous_real_toNNReal
  have hcHG : Continuous (fun r : ℝ => (H*G) (Real.toNNReal r)) :=
    (H*G).continuous.comp continuous_real_toNNReal
  have he : H s*(actualTimePrimitive G t-actualTimePrimitive G s)-
      (actualTimePrimitive (H*G) t-actualTimePrimitive (H*G) s)=
      ∫ r in (s:ℝ)..(t:ℝ),(H s-H (Real.toNNReal r))*G (Real.toNNReal r) := by
    rw [actualTimePrimitive_increment,actualTimePrimitive_increment,
      ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
        ((hcG.const_mul (H s)).intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
        (hcHG.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))]
    apply intervalIntegral.integral_congr
    intro r _
    change H s*G (Real.toNNReal r)-H (Real.toNNReal r)*G (Real.toNNReal r)=_
    ring
  rw [he]
  have hst' : (s:ℝ)≤(t:ℝ) := by exact_mod_cast hst
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s:ℝ)) (b := (t:ℝ))
    (f := fun r : ℝ => (H s-H (Real.toNNReal r))*G (Real.toNNReal r)) (C := ε*B) (by
      intro r hr
      rw [uIoc_of_le hst'] at hr
      have hrs : s≤Real.toNNReal r := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.1.le
      have hrt : Real.toNNReal r≤t := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      have hd : dist (⟨s,zero_le,hst.trans ht⟩ : Icc (0:ℝ≥0) T)
          ⟨Real.toNNReal r,zero_le,hrt.trans ht⟩<δ := by
        change |(s:ℝ)-(Real.toNNReal r:ℝ)|<δ
        rw [abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ)≤(Real.toNNReal r:ℝ) by exact_mod_cast hrs))]
        have hrt' : (Real.toNNReal r:ℝ)≤(t:ℝ) := by exact_mod_cast hrt
        linarith
      have hm := hmod hd
      change |H s-H (Real.toNNReal r)|<ε at hm
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul hm.le (hGB (Real.toNNReal r)) (abs_nonneg _) hε.le)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst')] using hi

private theorem source_weighted_clock_primitive_sum_tendsto
    (H G : ContinuousPath) (θ : ℝ≥0∞) (T : ℝ≥0)
    (B : ℝ) (hB : 0≤B) (hGB : ∀ q : ℝ≥0,|G q|≤B) :
    Tendsto (sourceWeightedClockPrimitiveSum H G θ T) atTop
      (𝓝 (∫ r in (0:ℝ)..(boundedClock θ T:ℝ),H (Real.toNNReal r)*G (Real.toNNReal r))) := by
  let Q : ContinuousPath := ⟨fun t => (boundedClock θ t:ℝ),
    NNReal.continuous_coe.comp (boundedStopClock_continuous θ)⟩
  let K := sourceCommonClockPath (actualTimePrimitive (H*G)) θ
  have hK0 : K 0=0 := by simp [K,sourceCommonClockPath,boundedClock,actualTimePrimitive]
  have htel (n : ℕ) : (∑ k : Fin (2^n),(K ((dyadicLeft T n k).val+dyadicStepWidth T n)-K (dyadicLeft T n k).val))=
      ∫ r in (0:ℝ)..(boundedClock θ T:ℝ),H (Real.toNNReal r)*G (Real.toNNReal r) := by
    rw [actual_dyadic_continuous_increment_sum,hK0,sub_zero]
    rfl
  have htelQ (n : ℕ) : (∑ k : Fin (2^n),(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val))=
      (boundedClock θ T:ℝ) := by
    rw [actual_dyadic_continuous_increment_sum]
    simp [Q,boundedClock]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(B*(T:ℝ)+1)
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨δ,hδ,hcell⟩ := weighted_time_primitive_uniform_cell_cost H G T B hB hGB η hη
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,←htel n]
  unfold sourceWeightedClockPrimitiveSum
  rw [←Finset.sum_sub_distrib]
  have hcost : |∑ k : Fin (2^n),(H (boundedClock θ (dyadicLeft T n k).val)*
      (actualTimePrimitive G (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
       actualTimePrimitive G (boundedClock θ (dyadicLeft T n k).val))-
      (K ((dyadicLeft T n k).val+dyadicStepWidth T n)-K (dyadicLeft T n k).val))|≤η*B*(T:ℝ) := by
    calc
      _ ≤ ∑ k : Fin (2^n),|H (boundedClock θ (dyadicLeft T n k).val)*
          (actualTimePrimitive G (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
           actualTimePrimitive G (boundedClock θ (dyadicLeft T n k).val))-
          (K ((dyadicLeft T n k).val+dyadicStepWidth T n)-K (dyadicLeft T n k).val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2^n),η*B*(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val) := by
        apply Finset.sum_le_sum
        intro k _
        exact hcell (boundedClock θ (dyadicLeft T n k).val)
          (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))
          (boundedStopClock_monotone θ (le_add_of_nonneg_right zero_le))
          ((boundedStopClock_le _ _).trans (actual_dyadic_right_endpoint_le T n k))
          ((bounded_source_clock_increment_le θ _ _ (le_add_of_nonneg_right zero_le)).trans_lt
            (by simpa only [NNReal.coe_add,add_sub_cancel_left] using hn))
      _ = η*B*(boundedClock θ T:ℝ) := by rw [←Finset.mul_sum,htelQ n]
      _ ≤ η*B*(T:ℝ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast boundedStopClock_le θ T) (mul_nonneg hη.le hB)
  apply hcost.trans_lt
  dsimp [η]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<B*(T:ℝ)+1)]
  nlinarith

private theorem source_weighted_clock_primitive_sum_abs_bound
    (H G : ContinuousPath) (θ : ℝ≥0∞) (T : ℝ≥0) (n : ℕ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hHA : ∀ q : ℝ≥0,|H q|≤A) (hGB : ∀ q : ℝ≥0,|G q|≤B) :
    |sourceWeightedClockPrimitiveSum H G θ T n|≤A*B*(T:ℝ) := by
  let Q : ContinuousPath := ⟨fun t => (boundedClock θ t:ℝ),
    NNReal.continuous_coe.comp (boundedStopClock_continuous θ)⟩
  have htel : (∑ k : Fin (2^n),(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val))=
      (boundedClock θ T:ℝ) := by rw [actual_dyadic_continuous_increment_sum];simp [Q,boundedClock]
  calc
    _ ≤ ∑ k : Fin (2^n),|H (boundedClock θ (dyadicLeft T n k).val)*
        (actualTimePrimitive G (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
          actualTimePrimitive G (boundedClock θ (dyadicLeft T n k).val))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (2^n),A*B*(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have hq := boundedStopClock_monotone θ (show (dyadicLeft T n k).val≤(dyadicLeft T n k).val+dyadicStepWidth T n from
        le_add_of_nonneg_right zero_le)
      have hi := actual_time_primitive_increment_abs_bound G B hGB _ _ hq
      have h : |H (boundedClock θ (dyadicLeft T n k).val)| *
          |actualTimePrimitive G (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
            actualTimePrimitive G (boundedClock θ (dyadicLeft T n k).val)| ≤
          A*(B*((boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n):ℝ)-
            (boundedClock θ (dyadicLeft T n k).val:ℝ))) :=
        mul_le_mul (hHA (boundedClock θ (dyadicLeft T n k).val)) hi (abs_nonneg _) hA
      change |H (boundedClock θ (dyadicLeft T n k).val)| *
        |actualTimePrimitive G (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
          actualTimePrimitive G (boundedClock θ (dyadicLeft T n k).val)| ≤
        A*B*((boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n):ℝ)-
          (boundedClock θ (dyadicLeft T n k).val:ℝ))
      simpa only [mul_assoc] using h
    _ = A*B*(boundedClock θ T:ℝ) := by rw [←Finset.mul_sum,htel]
    _ ≤ A*B*(T:ℝ) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast boundedStopClock_le θ T) (mul_nonneg hA hB)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
