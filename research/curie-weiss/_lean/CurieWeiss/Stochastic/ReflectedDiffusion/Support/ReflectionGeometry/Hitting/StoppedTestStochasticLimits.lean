module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedTestProfiles
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedIntegralConvergence
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.RawWeightedVariation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawQuadraticVariation

/-! Actual bounded stopped-response test profiles: integral and quadratic
limits with all adaptation, continuity and common bounds PRODUCED inside the
proof. No stochastic convergence or independence premise is supplied. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem canonical_stopped_test_integral_limit
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) b))
    (T : ℝ≥0) :
    let H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ :=
      (fun t W => G (canonicalStoppedPath h hp z hz f L hf hh b W t.val));
    ∃ Z : Lp ℝ 2 pathLaw,Integrable (fun W : C(ℝ≥0,ℝ) => Z W) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),Z W ∂pathLaw)=0 ∧
      TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n (canonicalEqualityHit h hp z hz f L hf hh b) H)
        atTop (fun W : C(ℝ≥0,ℝ) => Z W) := by
  dsimp only
  let H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ :=
    fun t W => G (canonicalStoppedPath h hp z hz f L hf hh b W t.val)
  have hτ := canonicalEqualityHit_isStoppingTime h hp z hz f L hf hh b hzb
  have hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t) :=
    fun t => canonical_stopped_test_measurable_natural h hp z hz f L hf hh b hzb G hG t.val
  have hc : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,Continuous (fun t : Icc 0 T => H t W) :=
    Filter.Eventually.of_forall (fun W =>
      (canonical_stopped_test_continuous h hp z hz f L hf hh b hzb G hG W).comp continuous_subtype_val)
  obtain ⟨C,hC,hB⟩ := canonical_stopped_test_bounded h hp z hz f L hf hh b hzb G hG
  have hb : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C :=
    Filter.Eventually.of_forall (fun W t => hB W t.val)
  let Z : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T
    (canonicalEqualityHit h hp z hz f L hf hh b) hτ H hHN hc C hC.le hb
  refine ⟨Z,?_,?_,?_⟩
  · exact actualRawStoppedIntegralLp_integrable T
      (canonicalEqualityHit h hp z hz f L hf hh b) hτ H hHN hc C hC.le hb
  · exact actualRawStoppedIntegralLp_mean_zero T
      (canonicalEqualityHit h hp z hz f L hf hh b) hτ H hHN hc C hC.le hb
  · exact actualRawStoppedDyadicSum_tendstoInMeasure T
      (canonicalEqualityHit h hp z hz f L hf hh b) hτ H hHN hc C hC.le hb

private theorem canonical_stopped_test_quadratic_limits
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) b))
    (T : ℝ≥0) :
    let H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ :=
      (fun t W => G (canonicalStoppedPath h hp z hz f L hf hh b W t.val));
    TendstoInMeasure pathLaw
      (fun n => actualRawStoppedDyadicQVSum T n (canonicalEqualityHit h hp z hz f L hf hh b) H)
      atTop (fun _ => (0:ℝ)) ∧
    TendstoInMeasure pathLaw
      (actualRawStoppedResponseNoiseCorrection h hp z hz f L hf hh T
        (canonicalEqualityHit h hp z hz f L hf hh b) H) atTop (fun _ => (0:ℝ)) := by
  dsimp only
  let H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ :=
    fun t W => G (canonicalStoppedPath h hp z hz f L hf hh b W t.val)
  have hτ := canonicalEqualityHit_isStoppingTime h hp z hz f L hf hh b hzb
  have hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t) :=
    fun t => canonical_stopped_test_measurable_natural h hp z hz f L hf hh b hzb G hG t.val
  obtain ⟨C,hC,hB⟩ := canonical_stopped_test_bounded h hp z hz f L hf hh b hzb G hG
  have hb : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C :=
    Filter.Eventually.of_forall (fun W t => hB W t.val)
  exact ⟨actualRawStoppedDyadicQVSum_tendstoInMeasure T
      (canonicalEqualityHit h hp z hz f L hf hh b) hτ H hHN C hC.le hb,
    actualRawStoppedResponseNoiseCorrection_tendstoInMeasure h hp z hz f L hf hh T
      (canonicalEqualityHit h hp z hz f L hf hh b) hτ H hHN C hC.le hb⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
