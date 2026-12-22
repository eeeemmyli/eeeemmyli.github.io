module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.CanonicalStopping

/-! Actual bounded stopping clock. Every value is finite before converting
from ENNReal, including samples with infinite first hitting time. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def boundedStopClock (τ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t:ℝ≥0∞) τ).toNNReal

private theorem boundedStopClock_finite (τ : ℝ≥0∞) (t : ℝ≥0) :
    min (t:ℝ≥0∞) τ≠∞ := ne_of_lt ((min_le_left _ _).trans_lt ENNReal.coe_lt_top)

private theorem boundedStopClock_coe (τ : ℝ≥0∞) (t : ℝ≥0) :
    (boundedStopClock τ t : ℝ≥0∞)=min (t:ℝ≥0∞) τ :=
  ENNReal.coe_toNNReal (boundedStopClock_finite τ t)

private theorem boundedStopClock_le (τ : ℝ≥0∞) (t : ℝ≥0) : boundedStopClock τ t≤t := by
  have H : (boundedStopClock τ t:ℝ≥0∞)≤(t:ℝ≥0∞) := by
    rw [boundedStopClock_coe]
    exact min_le_left _ _
  exact_mod_cast H

private theorem boundedStopClock_zero (τ : ℝ≥0∞) : boundedStopClock τ 0=0 := by
  simp [boundedStopClock]

private theorem boundedStopClock_top (t : ℝ≥0) : boundedStopClock ∞ t=t := by
  simp [boundedStopClock]

private theorem boundedStopClock_of_coe (r t : ℝ≥0) : boundedStopClock (r:ℝ≥0∞) t=min t r := by
  apply ENNReal.coe_injective
  rw [boundedStopClock_coe,ENNReal.coe_min]

private theorem boundedStopClock_before (τ : ℝ≥0∞) (t : ℝ≥0) (ht : (t:ℝ≥0∞)≤τ) :
    boundedStopClock τ t=t := by
  simp only [boundedStopClock,min_eq_left ht,ENNReal.toNNReal_coe]

private theorem boundedStopClock_monotone (τ : ℝ≥0∞) : Monotone (boundedStopClock τ) := by
  intro s t hst
  have H : min (s:ℝ≥0∞) τ≤min (t:ℝ≥0∞) τ :=
    min_le_min (by exact_mod_cast hst) le_rfl
  rw [← boundedStopClock_coe,← boundedStopClock_coe] at H
  exact_mod_cast H

private theorem boundedStopClock_continuous (τ : ℝ≥0∞) : Continuous (boundedStopClock τ) := by
  by_cases ht : τ=∞
  · subst τ
    have he : boundedStopClock ∞=(fun t : ℝ≥0 => t) := by
      funext t
      exact boundedStopClock_top t
    rw [he]
    exact continuous_id
  · have he : (τ.toNNReal:ℝ≥0∞)=τ := ENNReal.coe_toNNReal ht
    have hm : boundedStopClock τ=(fun t => min t τ.toNNReal) := by
      funext t
      calc
        _ = boundedStopClock (τ.toNNReal:ℝ≥0∞) t := congrArg (fun a => boundedStopClock a t) he.symm
        _ = _ := boundedStopClock_of_coe _ _
    rw [hm]
    exact continuous_id.min continuous_const

private def canonicalStopClock (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) : ℝ≥0 :=
  boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) t

private theorem canonicalStopClock_continuous (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) : Continuous (canonicalStopClock h hp z hz f L hf hh b W) :=
  boundedStopClock_continuous _

private theorem canonicalStopClock_measurable (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (t : ℝ≥0) :
    Measurable (fun W : C(ℝ≥0,ℝ) => canonicalStopClock h hp z hz f L hf hh b W t) := by
  exact ((measurable_const.min (canonicalEqualityHit_measurable h hp z hz f L hf hh b hzb)).ennreal_toNNReal)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
