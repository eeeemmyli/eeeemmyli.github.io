module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedDriftRiemann

/-! Actual strict-stopped weighted drift sums, not an abstract assumed
Riemann limit. Continuity is only for the genuine unmasked time profile. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem actual_stopped_weighted_drift_error_tendsto_zero
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (H : C(ℝ≥0,ℝ)) (T : ℝ≥0) (τ : ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
      H (dyadicLeft T n i).val*(canonicalDriftPart h hp z hz f L hf hh W
        ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val)-
      (canonicalWeightedDriftPart h hp z hz f L hf hh W H ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalWeightedDriftPart h hp z hz f L hf hh W H (dyadicLeft T n i).val) else 0)
      atTop (𝓝 0) := by
  obtain ⟨M,hM,hcost⟩ := canonical_weighted_drift_cell_cost_uniform h hp z hz f L hf hh W H T
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(M*(T:ℝ)+1)
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hcell⟩ := hcost η hη
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero]
  have he (i : Fin (2^n)) :
      (((dyadicLeft T n i).val+dyadicStepWidth T n:ℝ≥0):ℝ)-((dyadicLeft T n i).val:ℝ)=
      (dyadicStepWidth T n:ℝ) := by simp only [NNReal.coe_add,add_sub_cancel_left]
  have hb : |∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
      H (dyadicLeft T n i).val*(canonicalDriftPart h hp z hz f L hf hh W
        ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val)-
      (canonicalWeightedDriftPart h hp z hz f L hf hh W H ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalWeightedDriftPart h hp z hz f L hf hh W H (dyadicLeft T n i).val) else 0|≤η*M*(T:ℝ) := by
    calc
      _ ≤ ∑ i : Fin (2^n),|if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
        H (dyadicLeft T n i).val*(canonicalDriftPart h hp z hz f L hf hh W
          ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val)-
        (canonicalWeightedDriftPart h hp z hz f L hf hh W H ((dyadicLeft T n i).val+dyadicStepWidth T n)-
         canonicalWeightedDriftPart h hp z hz f L hf hh W H (dyadicLeft T n i).val) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2^n),η*M*(dyadicStepWidth T n:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · have HH := hcell (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n)
            (le_add_of_nonneg_right zero_le) (actual_dyadic_right_endpoint_le T n i)
            (by rw [he]; exact hn)
          simpa only [he] using HH
        · simp only [abs_zero]
          positivity
      _ = η*M*(T:ℝ) := by
        have htotal : (((2^n:ℕ):ℝ)*(dyadicStepWidth T n:ℝ))=(T:ℝ) := by
          exact_mod_cast actual_dyadic_clock_total T n
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [←htotal]
        ring
  apply hb.trans_lt
  dsimp [η]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<M*(T:ℝ)+1)]
  nlinarith

private theorem actual_stopped_weighted_drift_tendsto
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (H : C(ℝ≥0,ℝ)) (T : ℝ≥0) (τ : ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
      H (dyadicLeft T n i).val*(canonicalDriftPart h hp z hz f L hf hh W
        ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val) else 0)
      atTop (𝓝 (∫ r in (0:ℝ)..(boundedStopClock τ T:ℝ),H (Real.toNNReal r)*
        f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)))) := by
  have he := actual_stopped_weighted_drift_error_tendsto_zero h hp z hz f L hf hh W H T τ
  have hj := actual_stopped_dyadic_increment_tendsto (canonicalWeightedDriftPart h hp z hz f L hf hh W H) T τ
  have ht := he.add hj
  have hzero : canonicalWeightedDriftPart h hp z hz f L hf hh W H 0=0 := by
    simp only [canonicalWeightedDriftPart,ContinuousMap.coe_mk,NNReal.coe_zero,intervalIntegral.integral_same]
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
