module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCanonicalPhysical
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedTestProfiles
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.Padding

/-! Genuine all-physical-initial sigma terminal integral, with actual norm
convergence and zero mean. This alone is NOT a continuous source-SDE solution;
its terminal values must be identified with the actual Ito residual. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem genericCanonicalPhysical_sigma_terminal_L2 (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : ContinuousPath => I W) pathLaw ∧
      (∫ W : ContinuousPath,I W ∂pathLaw)=0 ∧
      Tendsto (fun n : ℕ => eLpNorm (fun W : ContinuousPath =>
        actualRawStoppedDyadicSum T n
          (canonicalEqualityHit h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
            (transformedDriftMap p) L hf hh (lampertiChart p 0))
          (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
            (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ))) W-I W) 2 pathLaw)
          atTop (𝓝 (0:ℝ≥0∞)) := by
  let z : ℝ := lampertiChart p v.val
  have hz : -1≤z := (generic_source_initial_chart_bounds p v).1
  have hzb : z≤lampertiChart p 0 := (generic_source_initial_chart_bounds p v).2
  let τ : ContinuousPath → ℝ≥0∞ := canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0)
  let G : ℝ → ℝ := fun y => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p y)/(p.N:ℝ))
  have hG : ContinuousOn G (Icc (-1:ℝ) (lampertiChart p 0)) :=
    ((raw_noise_continuous p).comp (inverseChart_continuous p)).continuousOn
  let H : Icc 0 T → ContinuousPath → ℝ := fun t W => G
    (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) W t.val)
  have hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t) :=
    fun t => canonical_stopped_test_measurable_natural h hp z hz _ L hf hh _ hzb G hG t.val
  have hc : ∀ᵐ W : ContinuousPath ∂pathLaw,Continuous (fun t : Icc 0 T => H t W) :=
    Filter.Eventually.of_forall (fun W =>
      (canonical_stopped_test_continuous h hp z hz _ L hf hh _ hzb G hG W).comp continuous_subtype_val)
  obtain ⟨C,hC,hB⟩ := canonical_stopped_test_bounded h hp z hz _ L hf hh _ hzb G hG
  have hb : ∀ᵐ W : ContinuousPath ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C :=
    Filter.Eventually.of_forall (fun W t => hB W t.val)
  have hτ := canonicalEqualityHit_isStoppingTime h hp z hz _ L hf hh _ hzb
  let I : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T τ hτ H hHN hc C hC.le hb
  let S : ℕ → Lp ℝ 2 pathLaw := fun n => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hb
  have hL : Tendsto S atTop (𝓝 I) :=
    (actualRawStoppedIntegralLp_characterization T τ hτ H hHN hc C hC.le hb).1
  refine ⟨I,actualRawStoppedIntegralLp_integrable T τ hτ H hHN hc C hC.le hb,
    actualRawStoppedIntegralLp_mean_zero T τ hτ H hHN hc C hC.le hb,?_⟩
  have hEd : Tendsto (fun n : ℕ => edist (S n) I) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [edist_self] using hL.edist (tendsto_const_nhds (x := I))
  have he (n : ℕ) : eLpNorm (fun W : ContinuousPath => actualRawStoppedDyadicSum T n τ H W-I W) 2 pathLaw=edist (S n) I := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [actualRawStoppedDyadicStepLp_ae T n τ hτ H hHN C hb] with W hS
    change actualRawStoppedDyadicSum T n τ H W-I W=S n W-I W
    rw [hS]
  change Tendsto (fun n : ℕ => eLpNorm (fun W : ContinuousPath => actualRawStoppedDyadicSum T n τ H W-I W) 2 pathLaw)
    atTop (𝓝 (0:ℝ≥0∞))
  simpa only [he] using hEd

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
