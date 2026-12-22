module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalRegulator
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.MaximumProfile

/-! The actual drift primitive and its compact-path increment control. The
bound is produced from the genuinely observed continuous profile; no global
bounded drift, random moment, or uniform-in-parameters bound is supplied. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def canonicalDriftPart (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)),
    ((intervalIntegral.differentiable_integral_of_continuous
      (f.continuous.comp ((canonicalResponseMap h hp z hz f L hf hh W).continuous.comp
        continuous_real_toNNReal))).continuous.comp NNReal.continuous_coe)⟩

private theorem canonicalDriftPart_increment (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (s t : ℝ≥0) :
    canonicalDriftPart h hp z hz f L hf hh W t-canonicalDriftPart h hp z hz f L hf hh W s=
      ∫ r in (s:ℝ)..(t:ℝ),f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)) := by
  have hc : Continuous (fun r : ℝ => f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r))) :=
    f.continuous.comp ((canonicalResponseMap h hp z hz f L hf hh W).continuous.comp continuous_real_toNNReal)
  have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (μ := volume) (0:ℝ) (s:ℝ))
    (hc.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
  change (∫ r in (0:ℝ)..(t:ℝ),_) - (∫ r in (0:ℝ)..(s:ℝ),_) = _
  linarith [H]

private theorem canonicalDriftPart_compact_profile_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    ∃ M : ℝ,0≤M ∧ ∀ r : ℝ≥0,r≤T → |f (canonicalResponseMap h hp z hz f L hf hh W r)|≤M := by
  let Y : C(Icc (0:ℝ≥0) T,ℝ) :=
    ⟨fun r => |f (canonicalResponseMap h hp z hz f L hf hh W r.val)|,
      (f.continuous.comp ((canonicalResponseMap h hp z hz f L hf hh W).continuous.comp continuous_subtype_val)).abs⟩
  let M := compactMaximum T Y
  have hb (r : ℝ≥0) (hr : r≤T) : |f (canonicalResponseMap h hp z hz f L hf hh W r)|≤M :=
    le_csSup (compactMaximum_bdd T Y) ⟨⟨r,zero_le,hr⟩,rfl⟩
  refine ⟨M,(abs_nonneg _).trans (hb 0 zero_le),hb⟩

private theorem canonicalDriftPart_increment_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (M : ℝ)
    (hM : ∀ r : ℝ≥0,r≤T → |f (canonicalResponseMap h hp z hz f L hf hh W r)|≤M)
    (s t : ℝ≥0) (hst : s≤t) (ht : t≤T) :
    |canonicalDriftPart h hp z hz f L hf hh W t-canonicalDriftPart h hp z hz f L hf hh W s|≤
      M*((t:ℝ)-(s:ℝ)) := by
  rw [canonicalDriftPart_increment]
  have hst' : (s:ℝ)≤(t:ℝ) := by exact_mod_cast hst
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s:ℝ)) (b := (t:ℝ))
    (f := fun r : ℝ => f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)))
    (C := M) (by
      intro r hr
      rw [uIoc_of_le hst'] at hr
      have hrnn : Real.toNNReal r≤t := by
        have H := Real.toNNReal_le_toNNReal hr.2
        simpa only [Real.toNNReal_coe] using H
      simpa only [Real.norm_eq_abs] using hM (Real.toNNReal r) (hrnn.trans ht))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst')] using H

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
