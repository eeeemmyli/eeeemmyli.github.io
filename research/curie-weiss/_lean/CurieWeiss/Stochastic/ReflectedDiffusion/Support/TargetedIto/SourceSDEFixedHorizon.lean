module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.CommonCollar
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedItoAssembly
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourcePhysicalProperties
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessSteps
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ExactCoefficients

/-! Fixed-time actual source SDE identity and actual raw sigma finite sums.
This is not yet a simultaneous all-time stochastic-integral version, reverse
SDE equivalence, or uniqueness theorem for all possible SDE solutions. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti GreenBackward GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def paperRegulator (p : Parameters) (i : Initial p) (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  let D : C(ℝ≥0,ℝ) := ⟨fun t => lampertiChart p (position p i.val)+(W t-W 0),by fun_prop⟩;
  ⟨regulator (curveDriftInput D (paperResponseMap p i W) (transformedDriftMap p)),regulator_continuous _⟩

private theorem paperRegulator_eq_canonical (p : Parameters) (i : Initial p)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : paperRegulator p i W=
      canonicalCorrection h hp (lampertiChart p (position p i.val))
        (paper_transformed_initial_bounds p i).1 (transformedDriftMap p) L hf hh W := by
  ext t
  change regulator (curveDriftInput
    (⟨fun t => lampertiChart p (position p i.val)+(W t-W 0),by fun_prop⟩ : C(ℝ≥0,ℝ))
    (paperResponseMap p i W) (transformedDriftMap p)) t=_
  rw [paperResponseMap_eq_canonical p i h hp L hf hh W]
  rfl

private theorem paper_source_SDE_fixed_horizon (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : C(ℝ≥0,ℝ) => I W) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),I W ∂pathLaw)=0 ∧
      TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n (paperEqualityHit p i)
          (fun t W => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
            (paperStoppedPhysicalMap p i W t.val)/(p.N:ℝ)))) atTop
        (fun W : C(ℝ≥0,ℝ) => I W) ∧
      ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,
        paperStoppedPhysicalMap p i W T=position p i.val+
          (∫ r in (0:ℝ)..(boundedStopClock (paperEqualityHit p i W) T:ℝ),
            CurieWeiss.exactDrift p.N (beta p) (paperStoppedPhysicalMap p i W (Real.toNNReal r)))+
          Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
            paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) T)+I W := by
  obtain ⟨a,b,ha,hb,hnoise,ρ,hρ,hdom,hg,hF,hFc,hsource⟩ := actual_source_joint_test_collar p
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  let z : ℝ := lampertiChart p (position p i.val)
  have hz : -1≤z := (paper_transformed_initial_bounds p i).1
  have hzb : z≤lampertiChart p 0 := (paper_transformed_initial_bounds p i).2
  let g := cappedRawInverse p a b ha hb hnoise
  obtain ⟨I,hInt,hMean,hConv,hIto⟩ := actual_stopped_Ito_fixed_horizon h hp z hz
    (transformedDriftMap p) L hf hh (lampertiChart p 0) hzb g
      (cappedRawInverse_continuous p a b ha hb hnoise) ρ hρ hg T
  have hprofile (t : Icc 0 T) (V : C(ℝ≥0,ℝ)) :
      deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V t.val)=
        Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i V t.val)/(p.N:ℝ)) := by
    let S := canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V
    have hrange : S t.val∈Icc (-1:ℝ) (lampertiChart p 0) :=
      ⟨canonicalStoppedPath_barrier h hp z hz _ L hf hh _ V _,
        canonicalStoppedPath_upper h hp z hz _ L hf hh _ hzb V _⟩
    rw [(cappedRawInverse_hasDerivAt p a b ha hb hnoise _
      (physical_image_inside_raw_open_image p a b ha hb hnoise hrange)).deriv,hsource _ hrange]
    change Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p (S t.val))/(p.N:ℝ))=_
    have heS : paperStoppedResponseMap p i V=S := paperStoppedResponseMap_eq_canonical p i h hp L hf hh V
    rw [←heS]
    rfl
  have hSum (n : ℕ) : actualRawStoppedDyadicSum T n
      (canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0))
      (fun t V => deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V t.val))=
      actualRawStoppedDyadicSum T n (paperEqualityHit p i)
        (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i V t.val)/(p.N:ℝ))) := by
    funext V
    unfold actualRawStoppedDyadicSum
    rw [paperEqualityHit_eq_canonical p i h hp L hf hh V]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    exact congrArg (fun c : ℝ => strictStoppedValue (dyadicLeft T n j).val
      (canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V) c*
      (V ((dyadicLeft T n j).val+dyadicStepWidth T n)-V (dyadicLeft T n j).val))
      (hprofile (dyadicLeft T n j) V)
  refine ⟨I,hInt,hMean,?_,?_⟩
  · simpa only [hSum] using hConv
  · filter_upwards [hIto] with W hW
    let Z := canonicalResponseMap h hp z hz (transformedDriftMap p) L hf hh W
    let S := canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) W
    let τ := canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) W
    let θ := boundedStopClock τ T
    have hrange (t : ℝ≥0) : S t∈Icc (-1:ℝ) (lampertiChart p 0) :=
      ⟨canonicalStoppedPath_barrier h hp z hz _ L hf hh _ W _,
        canonicalStoppedPath_upper h hp z hz _ L hf hh _ hzb W _⟩
    have hclock : θ=boundedStopClock (paperEqualityHit p i W) T := by
      dsimp only [θ,τ]
      rw [paperEqualityHit_eq_canonical p i h hp L hf hh W]
    have heS : paperStoppedResponseMap p i W=S := paperStoppedResponseMap_eq_canonical p i h hp L hf hh W
    have hsourcePhysical (t : ℝ≥0) : inverseChart p (S t)=paperStoppedPhysicalMap p i W t := by
      rw [←heS]
      rfl
    have hphysical (t : ℝ≥0) : g (S t)=paperStoppedPhysicalMap p i W t := by
      change cappedRawInverse p a b ha hb hnoise (S t)=_
      rw [hsource _ (hrange t)]
      exact hsourcePhysical t
    have hzval : g z=position p i.val := by
      change cappedRawInverse p a b ha hb hnoise z=position p i.val
      rw [hsource z ⟨hz,hzb⟩]
      change inverseChart p (lampertiChart p (position p i.val))=position p i.val
      exact inverseChart_chart p _
    have hc1 : ContinuousOn (deriv g) (Icc (-1:ℝ) (lampertiChart p 0)) := by
      intro y hy
      have H : ContDiffAt ℝ 1 (deriv g) y :=
        (hg y ⟨by linarith [hy.1],by linarith [hy.2]⟩).derivWithin (by norm_num)
      exact H.continuousAt.continuousWithinAt
    have hc2 := ambient_C2_second_derivative_continuousOn g (-1) (lampertiChart p 0)
      (fun y hy => hg y ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    have hA : Continuous (fun r : ℝ => deriv g (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r))) :=
      ((canonical_stopped_test_continuous h hp z hz _ L hf hh _ hzb (deriv g) hc1 W).comp continuous_real_toNNReal).mul
        ((transformedDriftMap p).continuous.comp (Z.continuous.comp continuous_real_toNNReal))
    have hB : Continuous (fun r : ℝ => deriv (deriv g) (S (Real.toNNReal r))/2) :=
      ((canonical_stopped_test_continuous h hp z hz _ L hf hh _ hzb (deriv (deriv g)) hc2 W).comp continuous_real_toNNReal).div_const 2
    have hθτ : (θ:ℝ≥0∞)≤τ := by rw [boundedStopClock_coe];exact min_le_right _ _
    have hgen (r : ℝ) (hr : r∈uIcc (0:ℝ) (θ:ℝ)) :
        deriv g (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r))+
          deriv (deriv g) (S (Real.toNNReal r))/2=
            CurieWeiss.exactDrift p.N (beta p) (paperStoppedPhysicalMap p i W (Real.toNNReal r)) := by
      rw [uIcc_of_le θ.coe_nonneg] at hr
      have hrθ : Real.toNNReal r≤θ := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      have hrs : (Real.toNNReal r:ℝ≥0∞)≤τ :=
        (show (Real.toNNReal r:ℝ≥0∞)≤(θ:ℝ≥0∞) by exact_mod_cast hrθ).trans hθτ
      have he := canonicalStoppedPath_before h hp z hz _ L hf hh _ W _ hrs
      rw [←he,←hsourcePhysical]
      exact source_C2_drift_match p a b ha hb hnoise _ (hrange _)
    have hcombined :
        (∫ r in (0:ℝ)..(θ:ℝ),deriv g (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r)))+
        (∫ r in (0:ℝ)..(θ:ℝ),deriv (deriv g) (S (Real.toNNReal r)))/2=
          ∫ r in (0:ℝ)..(θ:ℝ),CurieWeiss.exactDrift p.N (beta p) (paperStoppedPhysicalMap p i W (Real.toNNReal r)) := by
      rw [←intervalIntegral.integral_div,←intervalIntegral.integral_add
        (hA.intervalIntegrable (μ:=volume) 0 (θ:ℝ)) (hB.intervalIntegrable (μ:=volume) 0 (θ:ℝ))]
      exact intervalIntegral.integral_congr hgen
    have hreg : canonicalCorrection h hp z hz _ L hf hh W θ=paperRegulator p i W θ :=
      congrArg (fun K : C(ℝ≥0,ℝ) => K θ) (paperRegulator_eq_canonical p i h hp L hf hh W).symm
    change g (S T)-g z=I W+_+_+_ at hW
    rw [hphysical T,hzval,source_C2_regulator_factor p a b ha hb hnoise,hreg] at hW
    rw [←hclock]
    linarith [hW,hcombined]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
