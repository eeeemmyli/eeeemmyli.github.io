module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceSDEFixedHorizon
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCanonicalSigmaIntegral

/-! Actual all-v continuous residual, identified with the already constructed
stochastic integral before any source-solution certification. Definitions
alone do not close stochastic identification, Borel or adaptation obligations. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def genericPhysicalDriftPrimitive (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) : ContinuousPath :=
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),CurieWeiss.exactDrift p.N (beta p)
      (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)),
    ((intervalIntegral.differentiable_integral_of_continuous
      ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp
        ((genericCanonicalPhysical p v h hp L hf hh W).continuous.comp continuous_real_toNNReal))).continuous.comp
          NNReal.continuous_coe)⟩

private def genericPhysicalCorrection (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) : ContinuousPath :=
  let θ : C(ℝ≥0,ℝ≥0) := ⟨boundedStopClock (genericCanonicalHit p v h hp L hf hh W),boundedStopClock_continuous _⟩;
  let K := canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
    (transformedDriftMap p) L hf hh W;
  ⟨fun t => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*K (θ t),
    continuous_const.mul (K.continuous.comp θ.continuous)⟩

private def genericSigmaResidual (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) : ContinuousPath :=
  let θ : C(ℝ≥0,ℝ≥0) := ⟨boundedStopClock (genericCanonicalHit p v h hp L hf hh W),boundedStopClock_continuous _⟩;
  ⟨fun t => genericCanonicalPhysical p v h hp L hf hh W t-v.val-
      genericPhysicalDriftPrimitive p v h hp L hf hh W (θ t)-genericPhysicalCorrection p v h hp L hf hh W t,
    (((genericCanonicalPhysical p v h hp L hf hh W).continuous.sub continuous_const).sub
      ((genericPhysicalDriftPrimitive p v h hp L hf hh W).continuous.comp θ.continuous)).sub
        (genericPhysicalCorrection p v h hp L hf hh W).continuous⟩

private theorem genericSigmaResidual_genuine_terminal (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : ContinuousPath => I W) pathLaw ∧
      (∫ W : ContinuousPath,I W ∂pathLaw)=0 ∧
      (fun W : ContinuousPath => genericSigmaResidual p v h hp L hf hh W T)=ᵐ[pathLaw]
        (fun W : ContinuousPath => I W) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun W : ContinuousPath =>
        actualRawStoppedDyadicSum T n (genericCanonicalHit p v h hp L hf hh)
          (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
            (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ))) W-
        genericSigmaResidual p v h hp L hf hh W T) 2 pathLaw) atTop (𝓝 (0:ℝ≥0∞)) := by
  obtain ⟨I,hInt,hMean,hNorm⟩ := genericCanonicalPhysical_sigma_terminal_L2 p v h hp L hf hh T
  obtain ⟨J,hJInt,hJMean,hJConv,hSDE⟩ := generic_source_SDE_fixed_horizon p v h hp L hf hh T
  have hIConv := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0) hNorm
  have hIJ : (fun W : ContinuousPath => I W)=ᵐ[pathLaw](fun W : ContinuousPath => J W) :=
    tendstoInMeasure_ae_unique hIConv hJConv
  have hRI : (fun W : ContinuousPath => genericSigmaResidual p v h hp L hf hh W T)=ᵐ[pathLaw]
      (fun W : ContinuousPath => I W) := by
    filter_upwards [hSDE,hIJ] with W hW hEq
    change genericCanonicalPhysical p v h hp L hf hh W T-v.val-
      (∫ r in (0:ℝ)..(boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T:ℝ),
        CurieWeiss.exactDrift p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))-
      Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
        canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
          (transformedDriftMap p) L hf hh W
          (boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T)=I W
    linarith [hW,hEq]
  refine ⟨I,hInt,hMean,hRI,?_⟩
  have he (n : ℕ) : eLpNorm (fun W : ContinuousPath =>
      actualRawStoppedDyadicSum T n (genericCanonicalHit p v h hp L hf hh)
        (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ))) W-
      genericSigmaResidual p v h hp L hf hh W T) 2 pathLaw=
      eLpNorm (fun W : ContinuousPath =>
      actualRawStoppedDyadicSum T n (genericCanonicalHit p v h hp L hf hh)
        (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ))) W-I W) 2 pathLaw := by
    apply eLpNorm_congr_ae
    filter_upwards [hRI] with W hW
    rw [hW]
  have hτeq : genericCanonicalHit p v h hp L hf hh =
      canonicalEqualityHit h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
        (transformedDriftMap p) L hf hh (lampertiChart p 0) := by
    funext W
    rfl
  rw [hτeq] at he ⊢
  simpa only [he] using hNorm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
