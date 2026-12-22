module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedCausality

/-! Produced continuous, bounded, raw-natural profiles of the actual stopped
response. Constants depend on fixed test and compact physical interval, not
on the driving path; no parameter-uniform bound is asserted. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem canonical_stopped_test_continuous
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) b))
    (W : C(ℝ≥0,ℝ)) :
    Continuous (fun t : ℝ≥0 => G (canonicalStoppedPath h hp z hz f L hf hh b W t)) := by
  have hc : Continuous (fun x : Icc (-1) b => G x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hG
  have hx : Continuous (fun t : ℝ≥0 =>
      (⟨canonicalStoppedPath h hp z hz f L hf hh b W t,
        canonicalStoppedPath_barrier h hp z hz f L hf hh b W t,
        canonicalStoppedPath_upper h hp z hz f L hf hh b hzb W t⟩ : Icc (-1) b)) := by
    apply Continuous.subtype_mk
    exact (canonicalStoppedPath h hp z hz f L hf hh b W).continuous
  exact hc.comp hx

private theorem canonical_stopped_test_measurable_natural
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) b)) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => G (canonicalStoppedPath h hp z hz f L hf hh b W t)) := by
  have hc : Continuous (fun x : Icc (-1) b => G x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hG
  have hx : Measurable[actualBrownianNatural t] (fun W : C(ℝ≥0,ℝ) =>
      (⟨canonicalStoppedPath h hp z hz f L hf hh b W t,
        canonicalStoppedPath_barrier h hp z hz f L hf hh b W t,
        canonicalStoppedPath_upper h hp z hz f L hf hh b hzb W t⟩ : Icc (-1) b)) := by
    apply Measurable.subtype_mk
    exact canonicalStoppedPath_measurable_natural h hp z hz f L hf hh b hzb t
  exact hc.measurable.comp hx

private theorem canonical_stopped_test_bounded
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) b)) :
    ∃ C : ℝ,0<C ∧ ∀ W : C(ℝ≥0,ℝ),∀ t : ℝ≥0,
      |G (canonicalStoppedPath h hp z hz f L hf hh b W t)|≤C := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc : IsCompact (Icc (-1) b)).exists_isMaxOn
    ⟨z,hz,hzb⟩ hG.abs
  refine ⟨|G x|+1,by positivity,?_⟩
  intro W t
  have hr : canonicalStoppedPath h hp z hz f L hf hh b W t∈Icc (-1) b :=
    ⟨canonicalStoppedPath_barrier h hp z hz f L hf hh b W t,
      canonicalStoppedPath_upper h hp z hz f L hf hh b hzb W t⟩
  exact (hmax hr).trans (by linarith)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
