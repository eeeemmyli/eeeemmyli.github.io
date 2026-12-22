module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedSourcePathwiseUniqueness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedExistence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization
noncomputable section

                                                                              
                                                                              
                                                                    
private theorem generic_unstopped_source_explicit_canonical_pullback
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    IsUnstoppedSourceSolution p v μ F W
      (fun ω => upperCanonicalPhysical p v h hp L hf hh (W ω))
      (fun ω => upperPhysicalCorrection p v h hp L hf hh (W ω))
      (fun ω => upperSigmaResidual p v h hp L hf hh (W ω)) := by
  let Xc := upperCanonicalPhysical p v h hp L hf hh
  let Rc := upperPhysicalCorrection p v h hp L hf hh
  let Ic := upperSigmaResidual p v h hp L hf hh
  have hc : IsUnstoppedSourceSolution p v pathLaw actualBrownianNatural (fun w : ContinuousPath => w) Xc Rc Ic :=
    upperCanonicalUnstoppedSolution p v h hp L hf hh
  have hPull (P : ContinuousPath → Prop) (hP : ∀ᵐ w : ContinuousPath ∂pathLaw,P w) :
      ∀ᵐ ω : Ω ∂μ,P (W ω) := by
    have he : ∀ᵐ w : ContinuousPath ∂μ.map W,P w := by
      rw [filtered_brownian_path_law μ F W hW]
      exact hP
    exact ae_of_ae_map hW.measurable.aemeasurable he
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
    lowerBarrier := hPull _ hc.lowerBarrier
    integralLimit := ?_
    equation := hPull _ hc.equation }
  · intro t
    exact (hc.adaptedX t).comp (generic_brownian_path_measurable_past μ F W hW t)
  · intro t
    exact (hc.adaptedR t).comp (generic_brownian_path_measurable_past μ F W hW t)
  · intro t
    exact (hc.adaptedI t).comp (generic_brownian_path_measurable_past μ F W hW t)
  · intro T
    have hLim := filtered_brownian_L2_limit_pullback μ F W hW
      (fun n => unstoppedNoiseSum p Xc (fun w : ContinuousPath => w) T n)
      (fun w : ContinuousPath => Ic w T)
      (upperUnstopped_public_sum_measurable p v h hp L hf hh T)
      ((ContinuousMap.measurable_eval T).comp hc.measurableI) (hc.integralLimit T)
    simpa only [unstopped_source_sum_composition] using hLim

                                                                              
                                                                                 
                                                                                  
private theorem generic_unstopped_source_cross_space_law_unique_exact_type :
∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (p : Parameters) (v : SourceInitial)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (F₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁))
    (F₂ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₂))
    (W₁ X₁ R₁ I₁ : Ω₁ → ContinuousPath) (W₂ X₂ R₂ I₂ : Ω₂ → ContinuousPath),
  IsFilteredBrownian μ₁ F₁ W₁ → IsFilteredBrownian μ₂ F₂ W₂ →
  IsUnstoppedSourceSolution p v μ₁ F₁ W₁ X₁ R₁ I₁ →
  IsUnstoppedSourceSolution p v μ₂ F₂ W₂ X₂ R₂ I₂ → μ₁.map X₁=μ₂.map X₂ := by
  intro Ω₁ Ω₂ inst₁ inst₂ p v μ₁ instProb₁ μ₂ instProb₂ F₁ F₂
    W₁ X₁ R₁ I₁ W₂ X₂ R₂ I₂ hW₁ hW₂ hX₁ hX₂
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let Xc := upperCanonicalPhysical p v h hp L hf hh
  let Rc := upperPhysicalCorrection p v h hp L hf hh
  let Ic := upperSigmaResidual p v h hp L hf hh
  have hc : IsUnstoppedSourceSolution p v pathLaw actualBrownianNatural
      (fun w : ContinuousPath => w) Xc Rc Ic := upperCanonicalUnstoppedSolution p v h hp L hf hh
  have hPull₁ : IsUnstoppedSourceSolution p v μ₁ F₁ W₁
      (fun ω => Xc (W₁ ω)) (fun ω => Rc (W₁ ω)) (fun ω => Ic (W₁ ω)) :=
    generic_unstopped_source_explicit_canonical_pullback μ₁ F₁ W₁ hW₁ p v h hp L hf hh
  have hPull₂ : IsUnstoppedSourceSolution p v μ₂ F₂ W₂
      (fun ω => Xc (W₂ ω)) (fun ω => Rc (W₂ ω)) (fun ω => Ic (W₂ ω)) :=
    generic_unstopped_source_explicit_canonical_pullback μ₂ F₂ W₂ hW₂ p v h hp L hf hh
  have hEq₁ : X₁=ᵐ[μ₁](fun ω => Xc (W₁ ω)) :=
    (generic_unstopped_source_pathwise_unique_exact_type p v μ₁ F₁ W₁ hW₁
      X₁ R₁ I₁ (fun ω => Xc (W₁ ω)) (fun ω => Rc (W₁ ω)) (fun ω => Ic (W₁ ω)) hX₁ hPull₁).1
  have hEq₂ : X₂=ᵐ[μ₂](fun ω => Xc (W₂ ω)) :=
    (generic_unstopped_source_pathwise_unique_exact_type p v μ₂ F₂ W₂ hW₂
      X₂ R₂ I₂ (fun ω => Xc (W₂ ω)) (fun ω => Rc (W₂ ω)) (fun ω => Ic (W₂ ω)) hX₂ hPull₂).1
  have hLaw₁ : μ₁.map X₁=pathLaw.map Xc := by
    calc
      _ = μ₁.map (fun ω => Xc (W₁ ω)) := Measure.map_congr hEq₁
      _ = (μ₁.map W₁).map Xc := (Measure.map_map hc.measurableX hW₁.measurable).symm
      _ = pathLaw.map Xc := by rw [filtered_brownian_path_law μ₁ F₁ W₁ hW₁]
  have hLaw₂ : μ₂.map X₂=pathLaw.map Xc := by
    calc
      _ = μ₂.map (fun ω => Xc (W₂ ω)) := Measure.map_congr hEq₂
      _ = (μ₂.map W₂).map Xc := (Measure.map_map hc.measurableX hW₂.measurable).symm
      _ = pathLaw.map Xc := by rw [filtered_brownian_path_law μ₂ F₂ W₂ hW₂]
  exact hLaw₁.trans hLaw₂.symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
