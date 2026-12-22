module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UpperCanonicalUnstoppedSolution
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.FilteredLpPullback

/-! Exact approved GENERIC unSTOPPED existence proposition, with no source
solution or Wiener pushforward law assumed. Canonical existence, primitive
Brownian law identification and actual L2 transport are consumed internally.
This is staged proof text, not verification evidence or a uniqueness theorem. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization
noncomputable section

private theorem upperUnstopped_public_sum_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) (n : ℕ) :
    Measurable (unstoppedNoiseSum p (upperCanonicalPhysical p v h hp L hf hh)
      (fun w : ContinuousPath => w) T n) := by
  unfold unstoppedNoiseSum
  apply Finset.measurable_sum
  intro k _
  let s : ℝ≥0 := (k.val:ℝ≥0)*(T/(2:ℝ≥0)^n)
  let t : ℝ≥0 := s+T/(2:ℝ≥0)^n
  have hX := (ContinuousMap.measurable_eval s).comp
    (upperCanonicalPhysical_measurable p v h hp L hf hh)
  have hσ : Measurable (fun w : ContinuousPath =>
      extendedSigma p (upperCanonicalPhysical p v h hp L hf hh w s)) := by
    exact ((raw_noise_continuous p).comp
      (continuous_const.max (continuous_const.min continuous_id))).measurable.comp hX
  exact hσ.mul ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s))

private theorem generic_unstopped_source_exists
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (W : Ω → ContinuousPath)
    (hW : IsFilteredBrownian μ F W) :
    ∃ X R I : Ω → ContinuousPath,IsUnstoppedSourceSolution p v μ F W X R I := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let Xc := upperCanonicalPhysical p v h hp L hf hh
  let Rc := upperPhysicalCorrection p v h hp L hf hh
  let Ic := upperSigmaResidual p v h hp L hf hh
  have hc : IsUnstoppedSourceSolution p v pathLaw actualBrownianNatural
      (fun w : ContinuousPath => w) Xc Rc Ic :=
    upperCanonicalUnstoppedSolution p v h hp L hf hh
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

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
