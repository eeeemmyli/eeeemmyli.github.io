module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedPath

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem boundedEqualityClock_prefix (Z P : C(ℝ≥0,ℝ)) (b : ℝ) (t : ℝ≥0)
    (heq : ∀ r≤t,Z r=P r) :
    boundedStopClock (equalityHit Z b) t=boundedStopClock (equalityHit P b) t := by
  by_cases hp : equalityHit P b≤(t:ℝ≥0∞)
  · have hpf : equalityHit P b≠∞ := ne_of_lt (hp.trans_lt ENNReal.coe_lt_top)
    obtain ⟨r,hr,hrval,hrmin⟩ := equalityHit_attained P b hpf
    have hrt : r≤t := by rw [hr] at hp; exact_mod_cast hp
    have hzr : Z r=b := (heq r hrt).trans hrval
    have hz : equalityHit Z b≤(t:ℝ≥0∞) := (equalityHit_le_iff Z b t).mpr ⟨r,hrt,hzr⟩
    have hzf : equalityHit Z b≠∞ := ne_of_lt (hz.trans_lt ENNReal.coe_lt_top)
    obtain ⟨s,hs,hsval,hsmin⟩ := equalityHit_attained Z b hzf
    have hst : s≤t := by rw [hs] at hz; exact_mod_cast hz
    have hps : P s=b := (heq s hst).symm.trans hsval
    have hrs : r=s := le_antisymm (hrmin s hps) (hsmin r hzr)
    rw [hs,hr,hrs]
  · have hz : ¬equalityHit Z b≤(t:ℝ≥0∞) := by
      intro hzt
      obtain ⟨r,hrt,hrval⟩ := (equalityHit_le_iff Z b t).mp hzt
      exact hp ((equalityHit_le_iff P b t).mpr ⟨r,hrt,(heq r hrt).symm.trans hrval⟩)
    rw [boundedStopClock_before _ t (lt_of_not_ge hz).le,
      boundedStopClock_before _ t (lt_of_not_ge hp).le]

private theorem canonicalStopClock_causal (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (W V : C(ℝ≥0,ℝ)) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    canonicalStopClock h hp z hz f L hf hh b W T=canonicalStopClock h hp z hz f L hf hh b V T := by
  apply boundedEqualityClock_prefix (canonicalResponseMap h hp z hz f L hf hh W)
    (canonicalResponseMap h hp z hz f L hf hh V) b T
  intro r hr
  have H := canonicalResponseMap_causal h hp z hz f L hf hh W V T hWV
  exact congrArg (fun Q : C(Icc 0 T,ℝ) => Q ⟨r,zero_le,hr⟩) H

private theorem canonicalStoppedPath_causal (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (W V : C(ℝ≥0,ℝ)) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    canonicalStoppedPath h hp z hz f L hf hh b W T=canonicalStoppedPath h hp z hz f L hf hh b V T := by
  change canonicalResponseMap h hp z hz f L hf hh W (canonicalStopClock h hp z hz f L hf hh b W T)=
    canonicalResponseMap h hp z hz f L hf hh V (canonicalStopClock h hp z hz f L hf hh b V T)
  rw [canonicalStopClock_causal h hp z hz f L hf hh b W V T hWV]
  have hr : canonicalStopClock h hp z hz f L hf hh b V T≤T := boundedStopClock_le _ T
  have H := canonicalResponseMap_causal h hp z hz f L hf hh W V T hWV
  exact congrArg (fun Q : C(Icc 0 T,ℝ) => Q ⟨_,zero_le,hr⟩) H

private theorem canonicalStoppedPath_measurable_natural (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => canonicalStoppedPath h hp z hz f L hf hh b W t) := by
  have heval := (ContinuousMap.measurable_eval t).comp
    (canonicalStoppedPath_measurable h hp z hz f L hf hh b hzb)
  have hm := heval.comp (cutoffDriver_measurable_natural t)
  have he : (fun W : C(ℝ≥0,ℝ) => canonicalStoppedPath h hp z hz f L hf hh b W t)=
      (fun W : C(ℝ≥0,ℝ) => canonicalStoppedPath h hp z hz f L hf hh b (cutoffDriver t W) t) := by
    funext W
    apply canonicalStoppedPath_causal h hp z hz f L hf hh b W (cutoffDriver t W) t
    intro r hr
    change W r=W (min r t)
    rw [min_eq_left hr]
  rw [he]
  exact hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
