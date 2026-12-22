module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UpperGlobalResidual

/-! Actual canonical unSTOPPED source class. Genuine unmasked stochastic integral
limits are consumed; no desired source solution is a premise. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem upperUnstopped_public_sum_eq (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) (n : ℕ) (W : ContinuousPath) :
    unstoppedNoiseSum p (upperCanonicalPhysical p v h hp L hf hh) (fun w => w) T n W=
      actualRawStoppedDyadicSum T n (fun _ => ∞) (upperNoiseProfile p v h hp L hf hh T) W := by
  unfold unstoppedNoiseSum actualRawStoppedDyadicSum
  apply Finset.sum_congr rfl
  intro k _
  simp only [strictStoppedValue,dyadicLeft,dyadicStepWidth,upperNoiseProfile,ENNReal.coe_lt_top,
    if_true]

private theorem upperUnstopped_contact (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) (s t : ℝ≥0) (hst : s≤t)
    (hfree : ∀ r∈Ioc s t,-1<upperCanonicalPhysical p v h hp L hf hh W r) :
    upperPhysicalCorrection p v h hp L hf hh W s=upperPhysicalCorrection p v h hp L hf hh W t := by
  have hK := canonicalCorrection_contact h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W s t hst
  have hbar : ∀ r∈Ioc s t,-1<canonicalResponseMap h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W r := by
    intro r hr
    have hb := canonicalResponse_barrier h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W r
    rcases lt_or_eq_of_le hb with H|H
    · exact H
    · have hx := hfree r hr
      change (-1:ℝ) < inverseChart p (canonicalResponseMap h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W r) at hx
      rw [H.symm,inverseChart_left] at hx
      exact False.elim ((lt_irrefl (-1:ℝ)) hx)
  exact congrArg (fun r : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*r) (hK hbar).symm

private theorem upperCanonicalUnstoppedSolution (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    IsUnstoppedSourceSolution p v pathLaw actualBrownianNatural (fun W : ContinuousPath => W)
      (upperCanonicalPhysical p v h hp L hf hh) (upperPhysicalCorrection p v h hp L hf hh) (upperSigmaResidual p v h hp L hf hh) := by
  refine {
    measurableX := upperCanonicalPhysical_measurable p v h hp L hf hh
    measurableR := upperPhysicalCorrection_measurable p v h hp L hf hh
    measurableI := upperSigmaResidual_measurable p v h hp L hf hh
    adaptedX := ?_
    adaptedR := ?_
    adaptedI := ?_
    initial := ?_
    regulatorInitial := ?_
    regulatorMonotone := ?_
    regulatorContact := Filter.Eventually.of_forall (upperUnstopped_contact p v h hp L hf hh)
    lowerBarrier := ?_
    integralLimit := ?_
    equation := ?_ }
  · exact upper_causal_adapted _ (upperCanonicalPhysical_measurable p v h hp L hf hh)
      (upperCanonicalPhysical_causal p v h hp L hf hh)
  · exact upper_causal_adapted _ (upperPhysicalCorrection_measurable p v h hp L hf hh)
      (upperPhysicalCorrection_causal p v h hp L hf hh)
  · exact upper_causal_adapted _ (upperSigmaResidual_measurable p v h hp L hf hh)
      (upperSigmaResidual_causal p v h hp L hf hh)
  · apply Filter.Eventually.of_forall
    intro W
    change inverseChart p (canonicalResponseMap h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W 0)=v.val
    rw [canonicalResponse_initial,inverseChart_chart]
  · apply Filter.Eventually.of_forall
    intro W
    change Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W 0=0
    rw [canonicalCorrection_initial,mul_zero]
  · apply Filter.Eventually.of_forall
    intro W s t hst
    exact mul_le_mul_of_nonneg_left
      (canonicalCorrection_monotone h hp _ _ _ L hf hh W hst) (Real.sqrt_nonneg _)
  · apply Filter.Eventually.of_forall
    intro W t
    have hbar := (inverseChart_strictMono p).monotone
      (canonicalResponse_barrier h hp (lampertiChart p v.val)
        (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W t)
    rw [inverseChart_left] at hbar
    exact hbar
  · intro T
    simpa only [upperUnstopped_public_sum_eq] using upperSigmaResidual_genuine_terminal p v h hp L hf hh T
  · apply Filter.Eventually.of_forall
    intro W t
    change upperCanonicalPhysical p v h hp L hf hh W t=v.val+
      (∫ r in (0:ℝ)..(t:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))+
      (upperCanonicalPhysical p v h hp L hf hh W t-v.val-
        (∫ r in (0:ℝ)..(t:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-upperPhysicalCorrection p v h hp L hf hh W t)+upperPhysicalCorrection p v h hp L hf hh W t
    ring

private theorem actual_canonical_unstopped_source_exists (p : Parameters) (v : SourceInitial) :
    ∃ X R I : ContinuousPath → ContinuousPath,
      IsUnstoppedSourceSolution p v pathLaw actualBrownianNatural (fun W : ContinuousPath => W) X R I := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  exact ⟨upperCanonicalPhysical p v h hp L hf hh,upperPhysicalCorrection p v h hp L hf hh,upperSigmaResidual p v h hp L hf hh,upperCanonicalUnstoppedSolution p v h hp L hf hh⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
