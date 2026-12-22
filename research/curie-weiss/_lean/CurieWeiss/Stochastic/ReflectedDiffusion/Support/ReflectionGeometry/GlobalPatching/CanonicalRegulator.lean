module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalDrivingMap
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Contact

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def canonicalCorrection (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨regulator (curveDriftInput (canonicalDriver z hz W).val
      (canonicalResponseMap h hp z hz f L hf hh W) f),
    regulator_continuous _⟩

private theorem canonicalResponse_equation (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    canonicalResponseMap h hp z hz f L hf hh W t = z+(W t-W 0)+
      (∫ r in (0:ℝ)..(t:ℝ),f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)))+
      canonicalCorrection h hp z hz f L hf hh W t := by
  exact globalReflectedCurve_equation h hp (canonicalDriver z hz W).val
    (canonicalDriver z hz W).property f L hf hh t

private theorem canonicalCorrection_initial (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : canonicalCorrection h hp z hz f L hf hh W 0=0 := by
  apply regulator_zero
  change -1≤(canonicalDriver z hz W).val 0+
    (∫ r in (0:ℝ)..(0:ℝ),f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)))
  rw [canonicalDriver_initial,intervalIntegral.integral_same,add_zero]
  exact hz

private theorem canonicalCorrection_monotone (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : Monotone (canonicalCorrection h hp z hz f L hf hh W) :=
  regulator_monotone _

private theorem canonicalCorrection_contact (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (s t : ℝ≥0) (hst : s≤t)
    (hfree : ∀ r∈Ioc s t,-1<canonicalResponseMap h hp z hz f L hf hh W r) :
    canonicalCorrection h hp z hz f L hf hh W t=canonicalCorrection h hp z hz f L hf hh W s := by
  apply regulator_constant_on_contact_free_interval
  · exact hst
  · intro r hr
    have H := globalReflectedCurve_equation h hp (canonicalDriver z hz W).val
      (canonicalDriver z hz W).property f L hf hh r
    change canonicalResponseMap h hp z hz f L hf hh W r=
      curveDriftInput (canonicalDriver z hz W).val (canonicalResponseMap h hp z hz f L hf hh W) f r+
        regulator (curveDriftInput (canonicalDriver z hz W).val
          (canonicalResponseMap h hp z hz f L hf hh W) f) r at H
    rw [← H]
    exact hfree r hr

private theorem canonicalResponse_initial (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : canonicalResponseMap h hp z hz f L hf hh W 0=z :=
  (globalReflectedCurve_initial h hp (canonicalDriver z hz W).val
    (canonicalDriver z hz W).property f L hf hh).trans (canonicalDriver_initial z hz W)

private theorem canonicalResponse_barrier (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) : -1≤canonicalResponseMap h hp z hz f L hf hh W t :=
  globalReflectedCurve_barrier h hp (canonicalDriver z hz W).val
    (canonicalDriver z hz W).property f L hf hh t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
