module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceIntegralContinuousVersion
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact Borel measurability for actual continuous residuals. No completion
of the natural filtration or inference from AE terminal values is used. -/
set_option autoImplicit false
open Set MeasureTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem actual_path_primitive_random_time_measurable
    (Q : C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)) (hQ : Measurable Q)
    (f : ℝ → ℝ) (hf : Continuous f)
    (θ : C(ℝ≥0,ℝ) → ℝ≥0) (hθ : Measurable θ) :
    Measurable (fun W : C(ℝ≥0,ℝ) => ∫ r in (0:ℝ)..(θ W:ℝ),f (Q W (Real.toNNReal r))) := by
  have heval : Measurable (fun q : C(ℝ≥0,ℝ)×ℝ => Q q.1 (Real.toNNReal q.2)) :=
    (show Measurable (fun q : C(ℝ≥0,ℝ)×ℝ≥0 => q.1 q.2) from continuous_eval.measurable).comp
      ((hQ.comp measurable_fst).prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hset : MeasurableSet {q : C(ℝ≥0,ℝ)×ℝ | 0<q.2 ∧ q.2≤(θ q.1:ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hθ).comp measurable_fst))
  have hG := ((hf.measurable.comp heval).indicator hset).stronglyMeasurable
  have hInt : Measurable (fun W : C(ℝ≥0,ℝ) => ∫ r : ℝ,
      ({q : C(ℝ≥0,ℝ)×ℝ | 0<q.2 ∧ q.2≤(θ q.1:ℝ)}.indicator
        (fun q => f (Q q.1 (Real.toNNReal q.2)))) (W,r)) :=
    hG.integral_prod_right'.measurable
  convert hInt using 1
  funext W
  rw [intervalIntegral.integral_of_le (θ W).coe_nonneg,←integral_indicator measurableSet_Ioc]
  rfl

private theorem paperRegulator_random_time_measurable (p : Parameters) (i : Initial p)
    (θ : C(ℝ≥0,ℝ) → ℝ≥0) (hθ : Measurable θ) :
    Measurable (fun W : C(ℝ≥0,ℝ) => paperRegulator p i W (θ W)) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let z : ℝ := lampertiChart p (position p i.val)
  have hz : -1≤z := (paper_transformed_initial_bounds p i).1
  let Q := canonicalResponseMap h hp z hz (transformedDriftMap p) L hf hh
  have hQ : Measurable Q := canonicalResponseMap_measurable h hp z hz _ L hf hh
  have hZ : Measurable (fun W : C(ℝ≥0,ℝ) => Q W (θ W)) :=
    (show Measurable (fun q : C(ℝ≥0,ℝ)×ℝ≥0 => q.1 q.2) from continuous_eval.measurable).comp (hQ.prodMk hθ)
  have hW : Measurable (fun W : C(ℝ≥0,ℝ) => W (θ W)-W 0) :=
    ((show Measurable (fun q : C(ℝ≥0,ℝ)×ℝ≥0 => q.1 q.2) from continuous_eval.measurable).comp
      (measurable_id.prodMk hθ)).sub (ContinuousMap.measurable_eval 0)
  have hD := actual_path_primitive_random_time_measurable Q hQ (transformedDriftMap p)
    (transformedDriftMap p).continuous θ hθ
  have he : (fun W : C(ℝ≥0,ℝ) => paperRegulator p i W (θ W))=
      (fun W => Q W (θ W)-z-(W (θ W)-W 0)-
        ∫ r in (0:ℝ)..(θ W:ℝ),transformedDriftMap p (Q W (Real.toNNReal r))) := by
    funext W
    rw [paperRegulator_eq_canonical p i h hp L hf hh W]
    have H := canonicalResponse_equation h hp z hz _ L hf hh W (θ W)
    linarith [H]
  rw [he]
  exact ((hZ.sub_const z).sub hW).sub hD

private theorem paperSigmaIntegralResidual_measurable (p : Parameters) (i : Initial p) :
    Measurable (paperSigmaIntegralResidual p i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let θ : C(ℝ≥0,ℝ) → ℝ≥0 := fun W => boundedStopClock (paperEqualityHit p i W) t
  have hθ : Measurable θ := ((measurable_const.min (paperEqualityHit_measurable p i)).ennreal_toNNReal)
  have hD := actual_path_primitive_random_time_measurable (paperStoppedPhysicalMap p i)
    (paperStoppedPhysicalMap_measurable p i) (CurieWeiss.exactDrift p.N (beta p))
    (CurieWeiss.continuous_exactDrift p.N (beta p)) θ hθ
  have hX := (ContinuousMap.measurable_eval t).comp (paperStoppedPhysicalMap_measurable p i)
  have hK := paperRegulator_random_time_measurable p i θ hθ
  have he : (fun W : C(ℝ≥0,ℝ) => paperSigmaIntegralResidual p i W t)=
      (fun W => paperStoppedPhysicalMap p i W t-position p i.val-
        (∫ r in (0:ℝ)..(θ W:ℝ),CurieWeiss.exactDrift p.N (beta p)
          (paperStoppedPhysicalMap p i W (Real.toNNReal r)))-
        Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*paperRegulator p i W (θ W)) :=
    funext (fun W => paperSigmaIntegralResidual_characterization p i W t)
  rw [he]
  exact ((hX.sub_const _).sub hD).sub (measurable_const.mul hK)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
