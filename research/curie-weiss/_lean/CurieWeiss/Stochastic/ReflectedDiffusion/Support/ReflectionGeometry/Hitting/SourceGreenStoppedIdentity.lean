module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.CommonCollar
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.TransformedGenerator
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedItoAssembly
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourcePhysicalProperties

/-! Actual original-source Green stopped identity for the constructed path.
No SDE identification, finite hitting, or expected-clock estimate is assumed.
All auxiliary chart and ODE witnesses are discharged inside the proof. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti GreenBackward GaussianInstantiation.Realization
noncomputable section

private theorem paper_Green_stopped_identity (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : C(ℝ≥0,ℝ) => I W) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),I W ∂pathLaw)=0 ∧
      ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,
        actualGreenValue p (paperStoppedPhysicalMap p i W T)+
          (boundedStopClock (paperEqualityHit p i W) T:ℝ)=GD p i+I W := by
  obtain ⟨a,b,ha,hb,hnoise,ρ,hρ,hdom,hg,hF,hFc,hsource⟩ := actual_source_joint_test_collar p
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let z : ℝ := lampertiChart p (position p i.val)
  have hz : -1≤z := (paper_transformed_initial_bounds p i).1
  have hzb : z≤lampertiChart p 0 := (paper_transformed_initial_bounds p i).2
  let F : ℝ → ℝ := fun y => actualGreenValue p (cappedRawInverse p a b ha hb hnoise y)
  obtain ⟨I,hInt,hMean,hConv,hIto⟩ := actual_stopped_Ito_fixed_horizon h hp z hz
    (transformedDriftMap p) L hf hh (lampertiChart p 0) hzb F hFc ρ hρ hF T
  refine ⟨I,hInt,hMean,?_⟩
  filter_upwards [hIto] with W hW
  let Z : C(ℝ≥0,ℝ) := canonicalResponseMap h hp z hz (transformedDriftMap p) L hf hh W
  let S : C(ℝ≥0,ℝ) := canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) W
  let τ : ℝ≥0∞ := canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) W
  let θ : ℝ≥0 := boundedStopClock τ T
  have hrange (t : ℝ≥0) : S t∈Icc (-1:ℝ) (lampertiChart p 0) :=
    ⟨canonicalStoppedPath_barrier h hp z hz _ L hf hh _ W t,
      canonicalStoppedPath_upper h hp z hz _ L hf hh _ hzb W t⟩
  have h1 : ContinuousOn (deriv F) (Icc (-1:ℝ) (lampertiChart p 0)) := by
    intro y hy
    have H : ContDiffAt ℝ 1 (deriv F) y :=
      (hF y ⟨by linarith [hy.1],by linarith [hy.2]⟩).derivWithin (by norm_num)
    exact H.continuousAt.continuousWithinAt
  have h2 : ContinuousOn (deriv (deriv F)) (Icc (-1:ℝ) (lampertiChart p 0)) := by
    apply ambient_C2_second_derivative_continuousOn
    intro y hy
    exact hF y ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hc1 : Continuous (fun r : ℝ => deriv F (S (Real.toNNReal r))) :=
    (canonical_stopped_test_continuous h hp z hz _ L hf hh _ hzb (deriv F) h1 W).comp continuous_real_toNNReal
  have hc2 : Continuous (fun r : ℝ => deriv (deriv F) (S (Real.toNNReal r))) :=
    (canonical_stopped_test_continuous h hp z hz _ L hf hh _ hzb (deriv (deriv F)) h2 W).comp continuous_real_toNNReal
  have hcf : Continuous (fun r : ℝ => transformedDriftMap p (Z (Real.toNNReal r))) :=
    (transformedDriftMap p).continuous.comp (Z.continuous.comp continuous_real_toNNReal)
  have hA : Continuous (fun r : ℝ => deriv F (S (Real.toNNReal r))*
      transformedDriftMap p (Z (Real.toNNReal r))) := hc1.mul hcf
  have hB : Continuous (fun r : ℝ => deriv (deriv F) (S (Real.toNNReal r))/2) := hc2.div_const 2
  have hθτ : (θ:ℝ≥0∞)≤τ := by
    rw [boundedStopClock_coe]
    exact min_le_right _ _
  have hgen (r : ℝ) (hr : r∈uIcc (0:ℝ) (θ:ℝ)) :
      deriv F (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r))+
        deriv (deriv F) (S (Real.toNNReal r))/2 = -1 := by
    rw [uIcc_of_le θ.coe_nonneg] at hr
    have hrθ : Real.toNNReal r≤θ := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    have hrs : (Real.toNNReal r:ℝ≥0∞)≤τ :=
      (show (Real.toNNReal r:ℝ≥0∞)≤(θ:ℝ≥0∞) by exact_mod_cast hrθ).trans hθτ
    have he : S (Real.toNNReal r)=Z (Real.toNNReal r) :=
      canonicalStoppedPath_before h hp z hz _ L hf hh _ W _ hrs
    rw [←he]
    exact actualGreen_inverse_generator p a b ha hb hnoise _ (hrange _)
  have hcombined :
      (∫ r in (0:ℝ)..(θ:ℝ),deriv F (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r)))+
      (∫ r in (0:ℝ)..(θ:ℝ),deriv (deriv F) (S (Real.toNNReal r)))/2=-(θ:ℝ) := by
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_add
      (hA.intervalIntegrable (μ := volume) 0 (θ:ℝ))
      (hB.intervalIntegrable (μ := volume) 0 (θ:ℝ))]
    rw [intervalIntegral.integral_congr hgen,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul,mul_neg,mul_one]
  have hneumann : deriv F (-1)=0 := actualGreen_inverse_neumann p a b ha hb hnoise
  have hFT : F (S T)=actualGreenValue p (paperStoppedPhysicalMap p i W T) := by
    dsimp only [F]
    rw [hsource _ (hrange T)]
    change actualGreenValue p (inverseChart p (S T))=_
    have he : S=paperStoppedResponseMap p i W :=
      (paperStoppedResponseMap_eq_canonical p i h hp L hf hh W).symm
    rw [he]
    rfl
  have hFz : F z=GD p i := by
    dsimp only [F]
    rw [hsource z ⟨hz,hzb⟩]
    change actualGreenValue p (inverseChart p (lampertiChart p (position p i.val)))=_
    rw [inverseChart_chart,actualGreenValue_eq_literal_GD]
  have hclock : θ=boundedStopClock (paperEqualityHit p i W) T := by
    dsimp only [θ,τ]
    rw [paperEqualityHit_eq_canonical p i h hp L hf hh W]
  change F (S T)-F z=I W+_+_+_ at hW
  rw [hneumann,zero_mul,add_zero,hFT,hFz] at hW
  have hsum := hcombined
  rw [←hclock]
  linarith [hW,hsum]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
