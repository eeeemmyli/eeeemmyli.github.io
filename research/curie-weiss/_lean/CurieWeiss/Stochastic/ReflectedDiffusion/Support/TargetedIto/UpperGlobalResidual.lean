module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualUnstoppedTerminal
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericResidualAdaptation

/-! Actual continuous global residual, Borel realization and raw adaptation.
These are pointwise causal constructions; no null-set repair supplies adaptation. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem upper_extendedDrift_continuous (p : Parameters) : Continuous (extendedDrift p) :=
  (CurieWeiss.continuous_exactDrift p.N (beta p)).comp
    (continuous_const.max (continuous_const.min continuous_id))

private def upperPhysicalDriftPrimitive (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) : ContinuousPath :=
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)),
    ((intervalIntegral.differentiable_integral_of_continuous
      ((upper_extendedDrift_continuous p).comp
        ((upperCanonicalPhysical p v h hp L hf hh W).continuous.comp continuous_real_toNNReal))).continuous.comp NNReal.continuous_coe)⟩

private def upperPhysicalCorrection (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) : ContinuousPath :=
  ⟨fun t => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W t,
    continuous_const.mul (canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W).continuous⟩

private def upperSigmaResidual (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) : ContinuousPath :=
  ⟨fun t => upperCanonicalPhysical p v h hp L hf hh W t-v.val-upperPhysicalDriftPrimitive p v h hp L hf hh W t-upperPhysicalCorrection p v h hp L hf hh W t,
    (((upperCanonicalPhysical p v h hp L hf hh W).continuous.sub continuous_const).sub
      (upperPhysicalDriftPrimitive p v h hp L hf hh W).continuous).sub (upperPhysicalCorrection p v h hp L hf hh W).continuous⟩

private theorem upperCanonicalPhysical_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) : Measurable (upperCanonicalPhysical p v h hp L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (inverseChart_continuous p).measurable.comp
    ((ContinuousMap.measurable_eval t).comp (canonicalResponseMap_measurable h hp _ _ _ L hf hh))

private theorem upperPhysicalCorrection_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) : Measurable (upperPhysicalCorrection p v h hp L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (genericCanonicalCorrection_random_time_measurable h hp _ _ _ L hf hh
    (fun _ => t) measurable_const).const_mul _

private theorem upperSigmaResidual_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) : Measurable (upperSigmaResidual p v h hp L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hD := actual_path_primitive_random_time_measurable (upperCanonicalPhysical p v h hp L hf hh)
    (upperCanonicalPhysical_measurable p v h hp L hf hh) (extendedDrift p)
    (upper_extendedDrift_continuous p) (fun _ => t) measurable_const
  have hX := (ContinuousMap.measurable_eval t).comp (upperCanonicalPhysical_measurable p v h hp L hf hh)
  have hR := (ContinuousMap.measurable_eval t).comp (upperPhysicalCorrection_measurable p v h hp L hf hh)
  change Measurable (fun W : ContinuousPath => upperCanonicalPhysical p v h hp L hf hh W t-v.val-
    (∫ r in (0:ℝ)..(t:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-upperPhysicalCorrection p v h hp L hf hh W t)
  exact ((hX.sub_const v.val).sub hD).sub hR

private theorem upperCanonicalPhysical_causal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    upperCanonicalPhysical p v h hp L hf hh W T=upperCanonicalPhysical p v h hp L hf hh V T := by
  apply congrArg (inverseChart p)
  exact congrArg (fun Q : C(Icc 0 T,ℝ) => Q ⟨T,zero_le,le_rfl⟩)
    (canonicalResponseMap_causal h hp _ _ _ L hf hh W V T hWV)

private theorem upperPhysicalCorrection_causal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    upperPhysicalCorrection p v h hp L hf hh W T=upperPhysicalCorrection p v h hp L hf hh V T := by
  exact congrArg (fun r : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*r)
    (genericCanonicalCorrection_causal h hp _ _ _ L hf hh W V T hWV)

private theorem upperSigmaResidual_causal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W V : ContinuousPath) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    upperSigmaResidual p v h hp L hf hh W T=upperSigmaResidual p v h hp L hf hh V T := by
  have hD : (∫ r in (0:ℝ)..(T:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))=
      ∫ r in (0:ℝ)..(T:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh V (Real.toNNReal r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le T.coe_nonneg] at hr
    have hrT : Real.toNNReal r≤T := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    dsimp only
    rw [upperCanonicalPhysical_causal p v h hp L hf hh W V _
      (fun s hs => hWV s (hs.trans hrT))]
  change upperCanonicalPhysical p v h hp L hf hh W T-v.val-
    (∫ r in (0:ℝ)..(T:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-upperPhysicalCorrection p v h hp L hf hh W T=_
  rw [hD,upperCanonicalPhysical_causal p v h hp L hf hh W V T hWV,
    upperPhysicalCorrection_causal p v h hp L hf hh W V T hWV]
  rfl

private theorem upper_causal_adapted (G : ContinuousPath → ContinuousPath) (hG : Measurable G)
    (hc : ∀ W V T,(∀ r≤T,W r=V r) → G W T=G V T) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t] (fun W => G W t) := by
  have hm := ((ContinuousMap.measurable_eval t).comp hG).comp (cutoffDriver_measurable_natural t)
  have he : (fun W : ContinuousPath => G W t)=(fun W => G (cutoffDriver t W) t) := by
    funext W
    apply hc W (cutoffDriver t W) t
    intro r hr
    change W r=W (min r t)
    rw [min_eq_left hr]
  rw [he]
  exact hm

private theorem upperSigmaResidual_genuine_terminal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => eLpNorm (fun W : ContinuousPath =>
      actualRawStoppedDyadicSum T n (fun _ => ∞) (upperNoiseProfile p v h hp L hf hh T) W-
        upperSigmaResidual p v h hp L hf hh W T) 2 pathLaw) atTop (𝓝 0) := by
  obtain ⟨J,hInt,hMean,hNorm,hSDE⟩ := actual_unstopped_terminal_source_identity p v h hp L hf hh T
  have he (n : ℕ) : eLpNorm (fun W : ContinuousPath =>
      actualRawStoppedDyadicSum T n (fun _ => ∞) (upperNoiseProfile p v h hp L hf hh T) W-
        upperSigmaResidual p v h hp L hf hh W T) 2 pathLaw=
      eLpNorm (fun W : ContinuousPath =>
      actualRawStoppedDyadicSum T n (fun _ => ∞) (upperNoiseProfile p v h hp L hf hh T) W-J W) 2 pathLaw := by
    apply eLpNorm_congr_ae
    filter_upwards [hSDE] with W hW
    have hEq : upperSigmaResidual p v h hp L hf hh W T=J W := by
      change upperCanonicalPhysical p v h hp L hf hh W T-v.val-
        (∫ r in (0:ℝ)..(T:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-
        Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W T=J W
      linarith [hW]
    rw [hEq]
  simpa only [he] using hNorm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
