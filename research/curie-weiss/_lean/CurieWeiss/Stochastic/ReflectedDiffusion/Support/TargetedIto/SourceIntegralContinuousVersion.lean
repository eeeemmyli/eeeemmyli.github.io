module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceSDEFixedHorizon

/-! A literal continuous residual is identified with an ALREADY CONSTRUCTED
stochastic integral at every fixed horizon, by the proved source SDE theorem.
This is a continuous modification construction, not a definition bypassing
stochastic integration. Exact Borel/raw-adaptation is a separate obligation. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def paperPhysicalDriftPrimitive (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),CurieWeiss.exactDrift p.N (beta p)
      (paperStoppedPhysicalMap p i W (Real.toNNReal r)),
    ((intervalIntegral.differentiable_integral_of_continuous
      ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp
        ((paperStoppedPhysicalMap p i W).continuous.comp continuous_real_toNNReal))).continuous.comp
          NNReal.continuous_coe)⟩

private def paperSigmaIntegralResidual (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  let θ : C(ℝ≥0,ℝ≥0) := ⟨boundedStopClock (paperEqualityHit p i W),boundedStopClock_continuous _⟩;
  ⟨fun t => paperStoppedPhysicalMap p i W t-position p i.val-
      paperPhysicalDriftPrimitive p i W (θ t)-
      Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*paperRegulator p i W (θ t),
    (((paperStoppedPhysicalMap p i W).continuous.sub continuous_const).sub
      ((paperPhysicalDriftPrimitive p i W).continuous.comp θ.continuous)).sub
      (continuous_const.mul ((paperRegulator p i W).continuous.comp θ.continuous))⟩

private theorem paperSigmaIntegralResidual_characterization (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    paperSigmaIntegralResidual p i W t=paperStoppedPhysicalMap p i W t-position p i.val-
      (∫ r in (0:ℝ)..(boundedStopClock (paperEqualityHit p i W) t:ℝ),
        CurieWeiss.exactDrift p.N (beta p) (paperStoppedPhysicalMap p i W (Real.toNNReal r)))-
      Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
        paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t) := rfl

private theorem paperSigmaIntegralResidual_genuine_terminal (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : C(ℝ≥0,ℝ) => I W) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),I W ∂pathLaw)=0 ∧
      TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n (paperEqualityHit p i)
          (fun t W => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
            (paperStoppedPhysicalMap p i W t.val)/(p.N:ℝ)))) atTop
        (fun W : C(ℝ≥0,ℝ) => I W) ∧
      (fun W : C(ℝ≥0,ℝ) => paperSigmaIntegralResidual p i W T)=ᵐ[pathLaw]
        (fun W : C(ℝ≥0,ℝ) => I W) := by
  obtain ⟨I,hI,h0,hConv,hSDE⟩ := paper_source_SDE_fixed_horizon p i T
  refine ⟨I,hI,h0,hConv,?_⟩
  filter_upwards [hSDE] with W hW
  rw [paperSigmaIntegralResidual_characterization]
  linarith [hW]

private theorem paperSigmaIntegralResidual_integrable_mean_zero (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    Integrable (fun W : C(ℝ≥0,ℝ) => paperSigmaIntegralResidual p i W T) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),paperSigmaIntegralResidual p i W T ∂pathLaw)=0 := by
  obtain ⟨I,hI,h0,hConv,hEq⟩ := paperSigmaIntegralResidual_genuine_terminal p i T
  refine ⟨hI.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq]
  exact h0

private theorem paperSigmaIntegralResidual_raw_sum_tendsto (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    TendstoInMeasure pathLaw
      (fun n => actualRawStoppedDyadicSum T n (paperEqualityHit p i)
        (fun t W => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (paperStoppedPhysicalMap p i W t.val)/(p.N:ℝ)))) atTop
      (fun W : C(ℝ≥0,ℝ) => paperSigmaIntegralResidual p i W T) := by
  obtain ⟨I,hI,h0,hConv,hEq⟩ := paperSigmaIntegralResidual_genuine_terminal p i T
  exact hConv.congr (fun n => Filter.EventuallyEq.rfl) hEq.symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
