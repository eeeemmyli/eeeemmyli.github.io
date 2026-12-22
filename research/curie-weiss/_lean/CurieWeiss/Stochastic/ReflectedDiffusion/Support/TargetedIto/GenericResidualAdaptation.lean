module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericResidualBorel

/-! All-v pointwise prefix causality and exact raw-filtration adaptation.
No adaptation is inferred solely from almost-everywhere terminal equality. -/
set_option autoImplicit false
open Set MeasureTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private theorem genericCanonicalCorrection_causal
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    canonicalCorrection h hp z hz f L hf hh W T=canonicalCorrection h hp z hz f L hf hh V T := by
  have hQ (r : ℝ≥0) (hr : r≤T) :
      canonicalResponseMap h hp z hz f L hf hh W r=canonicalResponseMap h hp z hz f L hf hh V r :=
    congrArg (fun Q : C(Icc 0 T,ℝ) => Q ⟨r,zero_le,hr⟩)
      (canonicalResponseMap_causal h hp z hz f L hf hh W V T hWV)
  have hI : (∫ r in (0:ℝ)..(T:ℝ),f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)))=
      ∫ r in (0:ℝ)..(T:ℝ),f (canonicalResponseMap h hp z hz f L hf hh V (Real.toNNReal r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    have hrT : Real.toNNReal r≤T := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    dsimp only
    rw [hQ _ hrT]
  have hW := canonicalResponse_equation h hp z hz f L hf hh W T
  have hV := canonicalResponse_equation h hp z hz f L hf hh V T
  rw [hQ T le_rfl,hWV T le_rfl,hWV 0 zero_le,hI] at hW
  linarith [hW,hV]

private theorem genericCanonicalPhysical_causal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    genericCanonicalPhysical p v h hp L hf hh W T=genericCanonicalPhysical p v h hp L hf hh V T := by
  exact congrArg (inverseChart p)
    (canonicalStoppedPath_causal h hp _ _ _ L hf hh _ W V T hWV)

private theorem genericPhysicalCorrection_causal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    genericPhysicalCorrection p v h hp L hf hh W T=genericPhysicalCorrection p v h hp L hf hh V T := by
  have hθ : boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T=
      boundedStopClock (genericCanonicalHit p v h hp L hf hh V) T :=
    canonicalStopClock_causal h hp _ _ _ L hf hh _ W V T hWV
  change Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      canonicalCorrection h hp _ _ _ L hf hh W (boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T)=
    Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      canonicalCorrection h hp _ _ _ L hf hh V (boundedStopClock (genericCanonicalHit p v h hp L hf hh V) T)
  rw [hθ]
  congr 1
  exact genericCanonicalCorrection_causal h hp _ _ _ L hf hh W V _
    (fun r hr => hWV r (hr.trans (boundedStopClock_le _ T)))

private theorem genericSigmaResidual_causal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    genericSigmaResidual p v h hp L hf hh W T=genericSigmaResidual p v h hp L hf hh V T := by
  have hθ : boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T=
      boundedStopClock (genericCanonicalHit p v h hp L hf hh V) T :=
    canonicalStopClock_causal h hp _ _ _ L hf hh _ W V T hWV
  let θ := boundedStopClock (genericCanonicalHit p v h hp L hf hh V) T
  have hX (r : ℝ≥0) (hr : r≤T) :
      genericCanonicalPhysical p v h hp L hf hh W r=genericCanonicalPhysical p v h hp L hf hh V r :=
    genericCanonicalPhysical_causal p v h hp L hf hh W V r (fun s hs => hWV s (hs.trans hr))
  have hD : (∫ r in (0:ℝ)..(θ:ℝ),CurieWeiss.exactDrift p.N (beta p)
      (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))=
      ∫ r in (0:ℝ)..(θ:ℝ),CurieWeiss.exactDrift p.N (beta p)
        (genericCanonicalPhysical p v h hp L hf hh V (Real.toNNReal r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le θ.coe_nonneg] at hr
    have hrθ : Real.toNNReal r≤θ := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    dsimp only
    rw [hX _ (hrθ.trans (boundedStopClock_le _ T))]
  change genericCanonicalPhysical p v h hp L hf hh W T-v.val-
      (∫ r in (0:ℝ)..(boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T:ℝ),
        CurieWeiss.exactDrift p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-
        genericPhysicalCorrection p v h hp L hf hh W T=_
  rw [hθ,hX T le_rfl,genericPhysicalCorrection_causal p v h hp L hf hh W V T hWV]
  change genericCanonicalPhysical p v h hp L hf hh V T-v.val-
    (∫ r in (0:ℝ)..(θ:ℝ),CurieWeiss.exactDrift p.N (beta p)
      (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-genericPhysicalCorrection p v h hp L hf hh V T=_
  rw [hD]
  rfl

private theorem genericPhysicalCorrection_measurable_natural (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t] (fun W => genericPhysicalCorrection p v h hp L hf hh W t) := by
  have hm := ((ContinuousMap.measurable_eval t).comp
    (genericPhysicalCorrection_measurable p v h hp L hf hh)).comp (cutoffDriver_measurable_natural t)
  have he : (fun W : ContinuousPath => genericPhysicalCorrection p v h hp L hf hh W t)=
      (fun W => genericPhysicalCorrection p v h hp L hf hh (cutoffDriver t W) t) := by
    funext W
    apply genericPhysicalCorrection_causal p v h hp L hf hh W (cutoffDriver t W) t
    intro r hr
    change W r=W (min r t)
    rw [min_eq_left hr]
  rw [he]
  exact hm

private theorem genericSigmaResidual_measurable_natural (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t] (fun W => genericSigmaResidual p v h hp L hf hh W t) := by
  have hm := ((ContinuousMap.measurable_eval t).comp
    (genericSigmaResidual_measurable p v h hp L hf hh)).comp (cutoffDriver_measurable_natural t)
  have he : (fun W : ContinuousPath => genericSigmaResidual p v h hp L hf hh W t)=
      (fun W => genericSigmaResidual p v h hp L hf hh (cutoffDriver t W) t) := by
    funext W
    apply genericSigmaResidual_causal p v h hp L hf hh W (cutoffDriver t W) t
    intro r hr
    change W r=W (min r t)
    rw [min_eq_left hr]
  rw [he]
  exact hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
