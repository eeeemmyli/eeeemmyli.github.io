module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.BoundedClock

/-! Actual path stopped at its literal equality first hit, including infinity.
Finite-hit attainment is used, never assumed. No expected-hitting-time premise. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def canonicalStoppedPath (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => canonicalResponseMap h hp z hz f L hf hh W (canonicalStopClock h hp z hz f L hf hh b W t),
    (canonicalResponseMap h hp z hz f L hf hh W).continuous.comp
      (canonicalStopClock_continuous h hp z hz f L hf hh b W)⟩

private theorem canonicalStoppedPath_initial (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) : canonicalStoppedPath h hp z hz f L hf hh b W 0=z := by
  change canonicalResponseMap h hp z hz f L hf hh W
    (boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) 0)=z
  rw [boundedStopClock_zero,canonicalResponse_initial]

private theorem canonicalStoppedPath_before (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0)
    (ht : (t:ℝ≥0∞)≤canonicalEqualityHit h hp z hz f L hf hh b W) :
    canonicalStoppedPath h hp z hz f L hf hh b W t=canonicalResponseMap h hp z hz f L hf hh W t := by
  change canonicalResponseMap h hp z hz f L hf hh W
    (boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) t)=_
  rw [boundedStopClock_before _ t ht]

private theorem canonicalStoppedPath_after (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0)
    (ht : canonicalEqualityHit h hp z hz f L hf hh b W≤(t:ℝ≥0∞)) :
    canonicalStoppedPath h hp z hz f L hf hh b W t=b := by
  have hfin : canonicalEqualityHit h hp z hz f L hf hh b W≠∞ :=
    ne_of_lt (ht.trans_lt ENNReal.coe_lt_top)
  obtain ⟨r,hr,hval,_⟩ := canonicalEqualityHit_attained h hp z hz f L hf hh b W hfin
  have hrt : r≤t := by
    rw [hr] at ht
    exact_mod_cast ht
  change canonicalResponseMap h hp z hz f L hf hh W
    (boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) t)=b
  rw [hr,boundedStopClock_of_coe,min_eq_right hrt]
  exact hval

private theorem canonicalStoppedPath_never (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (ht : canonicalEqualityHit h hp z hz f L hf hh b W=∞) :
    canonicalStoppedPath h hp z hz f L hf hh b W=canonicalResponseMap h hp z hz f L hf hh W := by
  ext t
  change canonicalResponseMap h hp z hz f L hf hh W
    (boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) t)=_
  rw [ht,boundedStopClock_top]

private theorem canonicalStoppedPath_barrier (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) : -1≤canonicalStoppedPath h hp z hz f L hf hh b W t :=
  canonicalResponse_barrier h hp z hz f L hf hh W _

private theorem canonicalStoppedPath_upper (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    canonicalStoppedPath h hp z hz f L hf hh b W t≤b := by
  by_cases ht : canonicalEqualityHit h hp z hz f L hf hh b W≤(t:ℝ≥0∞)
  · rw [canonicalStoppedPath_after h hp z hz f L hf hh b W t ht]
  · have ht' : (t:ℝ≥0∞)≤canonicalEqualityHit h hp z hz f L hf hh b W := (lt_of_not_ge ht).le
    rw [canonicalStoppedPath_before h hp z hz f L hf hh b W t ht']
    by_contra hn
    have hbt : b<canonicalResponseMap h hp z hz f L hf hh W t := lt_of_not_ge hn
    have hi : canonicalResponseMap h hp z hz f L hf hh W 0≤b := by
      rw [canonicalResponse_initial]
      exact hzb
    have H := intermediate_value_Icc (show (0:ℝ≥0)≤t from zero_le)
      (canonicalResponseMap h hp z hz f L hf hh W).continuous.continuousOn ⟨hi,hbt.le⟩
    obtain ⟨r,hr,hval⟩ := H
    exact ht ((canonicalEqualityHit_le_iff h hp z hz f L hf hh b W t).mpr ⟨r,hr.2,hval⟩)

private theorem canonicalStoppedPath_measurable (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) :
    Measurable (canonicalStoppedPath h hp z hz f L hf hh b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have heval : Measurable (fun q : C(ℝ≥0,ℝ)×ℝ≥0 => q.1 q.2) :=
    (show Continuous (fun q : C(ℝ≥0,ℝ)×ℝ≥0 => q.1 q.2) from continuous_eval).measurable
  exact heval.comp ((canonicalResponseMap_measurable h hp z hz f L hf hh).prodMk
    (canonicalStopClock_measurable h hp z hz f L hf hh b hzb t))

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
