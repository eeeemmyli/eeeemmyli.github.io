module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericContinuousResidual
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceIntegralBorel

/-! Exact all-v Borel realization, rather than a null-set completion argument. -/
set_option autoImplicit false
open Set MeasureTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private theorem genericCanonicalCorrection_random_time_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (θ : ContinuousPath → ℝ≥0) (hθ : Measurable θ) :
    Measurable (fun W : ContinuousPath => canonicalCorrection h hp z hz f L hf hh W (θ W)) := by
  let Q := canonicalResponseMap h hp z hz f L hf hh
  have hQ : Measurable Q := canonicalResponseMap_measurable h hp z hz f L hf hh
  have hZ : Measurable (fun W : ContinuousPath => Q W (θ W)) :=
    (show Measurable (fun q : ContinuousPath×ℝ≥0 => q.1 q.2) from continuous_eval.measurable).comp (hQ.prodMk hθ)
  have hW : Measurable (fun W : ContinuousPath => W (θ W)-W 0) :=
    ((show Measurable (fun q : ContinuousPath×ℝ≥0 => q.1 q.2) from continuous_eval.measurable).comp
      (measurable_id.prodMk hθ)).sub (ContinuousMap.measurable_eval 0)
  have hD := actual_path_primitive_random_time_measurable Q hQ f f.continuous θ hθ
  have he : (fun W : ContinuousPath => canonicalCorrection h hp z hz f L hf hh W (θ W))=
      (fun W : ContinuousPath => Q W (θ W)-z-(W (θ W)-W 0)-
        ∫ r in (0:ℝ)..(θ W:ℝ),f (Q W (Real.toNNReal r))) := by
    funext W
    have H := canonicalResponse_equation h hp z hz f L hf hh W (θ W)
    linarith [H]
  rw [he]
  exact ((hZ.sub_const z).sub hW).sub hD

private theorem genericPhysicalCorrection_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    Measurable (genericPhysicalCorrection p v h hp L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hτ : Measurable (genericCanonicalHit p v h hp L hf hh) :=
    canonicalEqualityHit_measurable h hp _ _ _ L hf hh _ (generic_source_initial_chart_bounds p v).2
  have hθ : Measurable (fun W : ContinuousPath => boundedStopClock (genericCanonicalHit p v h hp L hf hh W) t) :=
    (measurable_const.min hτ).ennreal_toNNReal
  exact (genericCanonicalCorrection_random_time_measurable h hp _ _ _ L hf hh _ hθ).const_mul _

private theorem genericSigmaResidual_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    Measurable (genericSigmaResidual p v h hp L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let θ : ContinuousPath → ℝ≥0 := fun W => boundedStopClock (genericCanonicalHit p v h hp L hf hh W) t
  have hτ : Measurable (genericCanonicalHit p v h hp L hf hh) :=
    canonicalEqualityHit_measurable h hp _ _ _ L hf hh _ (generic_source_initial_chart_bounds p v).2
  have hθ : Measurable θ := (measurable_const.min hτ).ennreal_toNNReal
  have hD := actual_path_primitive_random_time_measurable
    (genericCanonicalPhysical p v h hp L hf hh) (genericCanonicalPhysical_measurable p v h hp L hf hh)
    (CurieWeiss.exactDrift p.N (beta p)) (CurieWeiss.continuous_exactDrift p.N (beta p)) θ hθ
  have hX := (ContinuousMap.measurable_eval t).comp (genericCanonicalPhysical_measurable p v h hp L hf hh)
  have hR := (ContinuousMap.measurable_eval t).comp (genericPhysicalCorrection_measurable p v h hp L hf hh)
  change Measurable (fun W : ContinuousPath => genericCanonicalPhysical p v h hp L hf hh W t-v.val-
    (∫ r in (0:ℝ)..(θ W:ℝ),CurieWeiss.exactDrift p.N (beta p)
      (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-
    genericPhysicalCorrection p v h hp L hf hh W t)
  exact ((hX.sub_const v.val).sub hD).sub hR

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
