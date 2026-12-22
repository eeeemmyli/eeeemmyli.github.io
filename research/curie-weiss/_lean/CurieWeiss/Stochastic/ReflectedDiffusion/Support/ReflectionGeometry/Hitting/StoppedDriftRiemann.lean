module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedDyadicTelescoping
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DriftPrimitive

/-! Genuine continuous weighted drift primitive and small-cell approximation.
The stop is strict; no stopped profile is claimed continuous. The terminal
sum convergence is not assumed as a hypothesis. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def canonicalWeightedDriftPart
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (H : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),H (Real.toNNReal r)*
      f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)),
    ((intervalIntegral.differentiable_integral_of_continuous
      ((H.continuous.comp continuous_real_toNNReal).mul
        (f.continuous.comp ((canonicalResponseMap h hp z hz f L hf hh W).continuous.comp
          continuous_real_toNNReal)))).continuous.comp NNReal.continuous_coe)⟩

private theorem canonicalWeightedDriftPart_increment
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (H : C(ℝ≥0,ℝ)) (s t : ℝ≥0) :
    canonicalWeightedDriftPart h hp z hz f L hf hh W H t-
      canonicalWeightedDriftPart h hp z hz f L hf hh W H s =
    ∫ r in (s:ℝ)..(t:ℝ),H (Real.toNNReal r)*
      f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)) := by
  have hc : Continuous (fun r : ℝ => H (Real.toNNReal r)*
      f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r))) :=
    (H.continuous.comp continuous_real_toNNReal).mul
      (f.continuous.comp ((canonicalResponseMap h hp z hz f L hf hh W).continuous.comp continuous_real_toNNReal))
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (μ := volume) (0:ℝ) (s:ℝ))
    (hc.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
  change (∫ r in (0:ℝ)..(t:ℝ),_)-(∫ r in (0:ℝ)..(s:ℝ),_)=_
  linarith [he]

private theorem canonical_weighted_drift_cell_cost
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (H : C(ℝ≥0,ℝ)) (T : ℝ≥0) (M ε : ℝ)
    (hM : 0≤M)
    (hbound : ∀ r : ℝ≥0,r≤T → |f (canonicalResponseMap h hp z hz f L hf hh W r)|≤M)
    (s t : ℝ≥0) (hst : s≤t) (ht : t≤T)
    (hmod : ∀ r∈Icc s t,|H s-H r|≤ε) :
    |H s*(canonicalDriftPart h hp z hz f L hf hh W t-
      canonicalDriftPart h hp z hz f L hf hh W s)-
      (canonicalWeightedDriftPart h hp z hz f L hf hh W H t-
        canonicalWeightedDriftPart h hp z hz f L hf hh W H s)|≤ε*M*((t:ℝ)-(s:ℝ)) := by
  let Y : ℝ → ℝ := fun r => f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r))
  have hY : Continuous Y := f.continuous.comp
    ((canonicalResponseMap h hp z hz f L hf hh W).continuous.comp continuous_real_toNNReal)
  have hHY : Continuous (fun r : ℝ => H (Real.toNNReal r)*Y r) :=
    (H.continuous.comp continuous_real_toNNReal).mul hY
  have hCY : Continuous (fun r : ℝ => H s*Y r) := continuous_const.mul hY
  rw [canonicalDriftPart_increment,canonicalWeightedDriftPart_increment,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
      (hCY.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
      (hHY.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))]
  have hst' : (s:ℝ)≤(t:ℝ) := by exact_mod_cast hst
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s:ℝ)) (b := (t:ℝ))
    (f := fun r : ℝ => H s*Y r-H (Real.toNNReal r)*Y r) (C := ε*M) (by
      intro r hr
      rw [uIoc_of_le hst'] at hr
      have hrs : s≤Real.toNNReal r := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.1.le
      have hrt : Real.toNNReal r≤t := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      rw [←sub_mul,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hmod _ ⟨hrs,hrt⟩) (hbound _ (hrt.trans ht))
        (abs_nonneg _) (le_trans (abs_nonneg _) (hmod _ ⟨hrs,hrt⟩)))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst')] using hi

private theorem canonical_weighted_drift_cell_cost_uniform
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (H : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    ∃ M : ℝ,0≤M ∧ ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧
      ∀ s t : ℝ≥0,s≤t → t≤T → (t:ℝ)-(s:ℝ)<δ →
      |H s*(canonicalDriftPart h hp z hz f L hf hh W t-
        canonicalDriftPart h hp z hz f L hf hh W s)-
        (canonicalWeightedDriftPart h hp z hz f L hf hh W H t-
          canonicalWeightedDriftPart h hp z hz f L hf hh W H s)|≤ε*M*((t:ℝ)-(s:ℝ)) := by
  obtain ⟨M,hM,hbound⟩ := canonicalDriftPart_compact_profile_bound h hp z hz f L hf hh W T
  refine ⟨M,hM,?_⟩
  intro ε hε
  have hu := CompactSpace.uniformContinuous_of_continuous
    (H.continuous.comp (continuous_subtype_val : Continuous (fun r : Icc (0:ℝ≥0) T => r.val)))
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t hst ht hmesh
  apply canonical_weighted_drift_cell_cost h hp z hz f L hf hh W H T M ε hM hbound s t hst ht
  intro r hr
  have hsT := hst.trans ht
  have hrT := hr.2.trans ht
  have hd : dist (⟨s,zero_le,hsT⟩ : Icc (0:ℝ≥0) T) ⟨r,zero_le,hrT⟩<δ := by
    change |(s:ℝ)-(r:ℝ)|<δ
    have hsr : (s:ℝ)≤(r:ℝ) := by exact_mod_cast hr.1
    have hrt : (r:ℝ)≤(t:ℝ) := by exact_mod_cast hr.2
    rw [abs_of_nonpos (sub_nonpos.mpr hsr)]
    linarith
  have HH := hmod hd
  change dist (H s) (H r)<ε at HH
  simpa only [Real.dist_eq] using HH.le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
