module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.EqualityHit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.MaximumProfile
import Mathlib.Probability.Process.Stopping

/-! Actual continuous-time equality hitting is a raw-natural stopping time.
The exact infinity-valued first hit is preserved; no hitting finiteness,
completed/right-continuous filtration, or countable time domain is assumed. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem canonicalEqualityHit_maximum_event (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    canonicalEqualityHit h hp z hz f L hf hh b W≤(t : ℝ≥0∞) ↔
      b≤compactMaximum t (driverRestriction t (canonicalResponseMap h hp z hz f L hf hh W)) :=
  (canonicalEqualityHit_le_iff h hp z hz f L hf hh b W t).trans
    (canonical_equality_hit_iff_maximum h hp z hz f L hf hh b hzb W t)

private theorem canonicalEqualityHit_isStoppingTime (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) :
    IsStoppingTime actualBrownianNatural (canonicalEqualityHit h hp z hz f L hf hh b) := by
  intro t
  change MeasurableSet[actualBrownianNatural t]
    {W : C(ℝ≥0,ℝ) | canonicalEqualityHit h hp z hz f L hf hh b W≤(t : ℝ≥0∞)}
  have he : {W : C(ℝ≥0,ℝ) | canonicalEqualityHit h hp z hz f L hf hh b W≤(t : ℝ≥0∞)} =
      {W : C(ℝ≥0,ℝ) | b≤compactMaximum t
        (driverRestriction t (canonicalResponseMap h hp z hz f L hf hh W))} := by
    ext W
    exact canonicalEqualityHit_maximum_event h hp z hz f L hf hh b hzb W t
  rw [he]
  exact measurableSet_le measurable_const (canonicalMaximum_measurable_natural h hp z hz f L hf hh t)

private theorem canonicalEqualityHit_measurable (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) :
    Measurable (canonicalEqualityHit h hp z hz f L hf hh b) :=
  (canonicalEqualityHit_isStoppingTime h hp z hz f L hf hh b hzb).measurable'

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
