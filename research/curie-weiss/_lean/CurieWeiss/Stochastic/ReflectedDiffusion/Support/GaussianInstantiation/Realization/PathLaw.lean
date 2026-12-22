module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.MeasurableExtension
import Mathlib.MeasureTheory.Measure.Restrict

/-!
Private literal witness measures: comap to the genuine full-measure good
subtype and pushforward by the proved measurable continuous extension.
The original countable law is recovered exactly, without conditioning or
renormalization. No unfinished Brownian-law theorem is imported.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
noncomputable section

private def goodLaw : Measure GoodSample :=
  (gaussianSequenceLaw dyadicTime).comap (Subtype.val : GoodSample → (ℕ → ℝ))

private theorem goodLaw_probability : IsProbabilityMeasure goodLaw := by
  letI : IsProbabilityMeasure (gaussianSequenceLaw dyadicTime) :=
    gaussianSequenceLaw_probability dyadicTime
  apply (MeasurableEmbedding.subtype_coe dyadicGood_measurable).isProbabilityMeasure_comap
  simpa only [Subtype.range_coe] using dyadicGood_ae

private theorem goodLaw_map_val :
    goodLaw.map (Subtype.val : GoodSample → (ℕ → ℝ)) = gaussianSequenceLaw dyadicTime := by
  change ((gaussianSequenceLaw dyadicTime).comap
    (Subtype.val : GoodSample → (ℕ → ℝ))).map Subtype.val = _
  rw [map_comap_subtype_coe dyadicGood_measurable,
    Measure.restrict_eq_self_of_ae_mem dyadicGood_ae]

private def pathLaw : Measure C(ℝ≥0, ℝ) := goodLaw.map extension

private theorem pathLaw_probability : IsProbabilityMeasure pathLaw := by
  letI : IsProbabilityMeasure goodLaw := goodLaw_probability
  change IsProbabilityMeasure (goodLaw.map extension)
  infer_instance

private theorem path_eval_measurable (s : ℝ≥0) :
    Measurable (fun f : C(ℝ≥0, ℝ) => f s) := ContinuousMap.measurable_eval s

private theorem path_joint_eval_measurable :
    Measurable (fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1 q.2) := by
  exact (show Continuous (fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1 q.2) from continuous_eval).measurable

private theorem extension_joint_eval_measurable :
    Measurable (fun q : GoodSample × ℝ≥0 => extension q.1 q.2) := by
  exact path_joint_eval_measurable.comp
    ((extension_measurable.comp measurable_fst).prodMk measurable_snd)

private theorem pathLaw_dyadic_finite_read (m : ℕ) (j : Fin m → ℕ) :
    pathLaw.map (fun f : C(ℝ≥0, ℝ) => fun a : Fin m => f (dyadicTime (j a))) =
      (gaussianSequenceLaw dyadicTime).map (fun x : ℕ → ℝ => fun a : Fin m => x (j a)) := by
  have hp : Measurable (fun f : C(ℝ≥0, ℝ) => fun a : Fin m => f (dyadicTime (j a))) := by
    apply measurable_pi_lambda
    intro a
    exact path_eval_measurable _
  have hr : Measurable (fun x : ℕ → ℝ => fun a : Fin m => x (j a)) := by
    apply measurable_pi_lambda
    intro a
    exact measurable_pi_apply (X := fun _ : ℕ => ℝ) (j a)
  calc
    _ = goodLaw.map ((fun f : C(ℝ≥0, ℝ) => fun a : Fin m => f (dyadicTime (j a))) ∘
        extension) := Measure.map_map hp extension_measurable
    _ = goodLaw.map ((fun x : ℕ → ℝ => fun a : Fin m => x (j a)) ∘
        (Subtype.val : GoodSample → (ℕ → ℝ))) := by
      congr 1
      funext x a
      exact extension_agrees x (j a)
    _ = (goodLaw.map (Subtype.val : GoodSample → (ℕ → ℝ))).map
        (fun x : ℕ → ℝ => fun a : Fin m => x (j a)) :=
      (Measure.map_map hr measurable_subtype_coe).symm
    _ = _ := by rw [goodLaw_map_val]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
