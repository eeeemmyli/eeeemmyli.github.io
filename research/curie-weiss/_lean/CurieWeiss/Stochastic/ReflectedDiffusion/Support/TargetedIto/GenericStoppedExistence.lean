module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCanonicalSolution
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.FilteredLpPullback

                                                                        
                                                                          
                                                                            
                                                                     
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization
noncomputable section

private theorem genericCanonicalPhysical_public_sum_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) (n : ℕ) :
    Measurable (stoppedNoiseSum p (genericCanonicalPhysical p v h hp L hf hh) (fun w : ContinuousPath => w) T n) := by
  have hτ : Measurable (fun w : ContinuousPath => firstZeroHit (genericCanonicalPhysical p v h hp L hf hh w)) := by
    have he : (fun w : ContinuousPath => firstZeroHit (genericCanonicalPhysical p v h hp L hf hh w))=
        genericCanonicalHit p v h hp L hf hh := funext (genericCanonicalPhysical_firstZeroHit p v h hp L hf hh)
    rw [he]
    exact canonicalEqualityHit_measurable h hp _ _ _ L hf hh _ (generic_source_initial_chart_bounds p v).2
  unfold stoppedNoiseSum
  apply Finset.measurable_sum
  intro k _
  let s : ℝ≥0 := (k.val:ℝ≥0)*(T/(2:ℝ≥0)^n)
  let t : ℝ≥0 := s+T/(2:ℝ≥0)^n
  have hX := (ContinuousMap.measurable_eval s).comp (genericCanonicalPhysical_measurable p v h hp L hf hh)
  have hσ : Measurable (fun w : ContinuousPath => extendedSigma p (genericCanonicalPhysical p v h hp L hf hh w s)) := by
    have he : (fun w : ContinuousPath => extendedSigma p (genericCanonicalPhysical p v h hp L hf hh w s))=
        (fun w : ContinuousPath => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (genericCanonicalPhysical p v h hp L hf hh w s)/(p.N:ℝ))) :=
      funext (fun w => (generic_source_coefficients_agree p _ (genericCanonicalPhysical_range p v h hp L hf hh w s)).2)
    rw [he]
    exact (raw_noise_continuous p).measurable.comp hX
  have hΔ : Measurable (fun w : ContinuousPath => w t-w s) :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  exact Measurable.ite (measurableSet_lt measurable_const hτ) (hσ.mul hΔ) measurable_const

private theorem generic_stopped_source_exists
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (W : Ω → ContinuousPath)
    (hW : IsFilteredBrownian μ F W) :
    ∃ X R I : Ω → ContinuousPath,IsStoppedSourceSolution p v μ F W X R I := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let Xc := genericCanonicalPhysical p v h hp L hf hh
  let Rc := genericPhysicalCorrection p v h hp L hf hh
  let Ic := genericSigmaResidual p v h hp L hf hh
  have hc : IsStoppedSourceSolution p v pathLaw actualBrownianNatural (fun w : ContinuousPath => w) Xc Rc Ic :=
    genericCanonicalSolution p v h hp L hf hh
  have hPull (P : ContinuousPath → Prop) (hP : ∀ᵐ w : ContinuousPath ∂pathLaw,P w) :
      ∀ᵐ ω : Ω ∂μ,P (W ω) := by
    have he : ∀ᵐ w : ContinuousPath ∂μ.map W,P w := by
      rw [filtered_brownian_path_law μ F W hW]
      exact hP
    exact ae_of_ae_map hW.measurable.aemeasurable he
  refine ⟨(fun ω => Xc (W ω)),(fun ω => Rc (W ω)),(fun ω => Ic (W ω)),?_⟩
  refine {
    measurableX := hc.measurableX.comp hW.measurable
    measurableR := hc.measurableR.comp hW.measurable
    measurableI := hc.measurableI.comp hW.measurable
    adaptedX := ?_
    adaptedR := ?_
    adaptedI := ?_
    initial := hPull _ hc.initial
    regulatorInitial := hPull _ hc.regulatorInitial
    regulatorMonotone := hPull _ hc.regulatorMonotone
    regulatorContact := hPull _ hc.regulatorContact
    physical := hPull _ hc.physical
    absorbed := hPull _ hc.absorbed
    integralLimit := ?_
    equation := hPull _ hc.equation }
  · intro t
    exact (hc.adaptedX t).comp (generic_brownian_path_measurable_past μ F W hW t)
  · intro t
    exact (hc.adaptedR t).comp (generic_brownian_path_measurable_past μ F W hW t)
  · intro t
    exact (hc.adaptedI t).comp (generic_brownian_path_measurable_past μ F W hW t)
  · intro T
    have he (n : ℕ) := stopped_source_sum_L2_error_pullback μ F W hW p Xc Ic T n
      (genericCanonicalPhysical_public_sum_measurable p v h hp L hf hh T n) hc.measurableI
    have hLim := hc.integralLimit T
    simpa only [he] using hLim

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
