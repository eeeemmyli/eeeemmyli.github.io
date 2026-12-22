module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCanonicalPhysical
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceSDEFixedHorizon

/-! Fixed-horizon source SDE identity for all physical initial values.
Auxiliary ODE data are technical helper inputs, to be produced INSIDE the
approved all-v source existence theorem. Not a source uniqueness result. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GreenBackward GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def genericCanonicalHit (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) : ℝ≥0∞ :=
  canonicalEqualityHit h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
    (transformedDriftMap p) L hf hh (lampertiChart p 0) W

private theorem generic_source_SDE_fixed_horizon (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : C(ℝ≥0,ℝ) => I W) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),I W ∂pathLaw)=0 ∧
      TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n (genericCanonicalHit p v h hp L hf hh)
          (fun t W => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
            (genericCanonicalPhysical p v h hp L hf hh W t.val)/(p.N:ℝ)))) atTop
        (fun W : C(ℝ≥0,ℝ) => I W) ∧
      ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,
        genericCanonicalPhysical p v h hp L hf hh W T=v.val+
          (∫ r in (0:ℝ)..(boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T:ℝ),
            CurieWeiss.exactDrift p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))+
          Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
            (canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh) W (boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T)+I W := by
  obtain ⟨a,b,ha,hb,hnoise,ρ,hρ,hdom,hg,hF,hFc,hsource⟩ := actual_source_joint_test_collar p
  let z : ℝ := lampertiChart p (v.val)
  have hz : -1≤z := (generic_source_initial_chart_bounds p v).1
  have hzb : z≤lampertiChart p 0 := (generic_source_initial_chart_bounds p v).2
  let g := cappedRawInverse p a b ha hb hnoise
  obtain ⟨I,hInt,hMean,hConv,hIto⟩ := actual_stopped_Ito_fixed_horizon h hp z hz
    (transformedDriftMap p) L hf hh (lampertiChart p 0) hzb g
      (cappedRawInverse_continuous p a b ha hb hnoise) ρ hρ hg T
  have hprofile (t : Icc 0 T) (V : C(ℝ≥0,ℝ)) :
      deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V t.val)=
        Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ)) := by
    let S := canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V
    have hrange : S t.val∈Icc (-1:ℝ) (lampertiChart p 0) :=
      ⟨canonicalStoppedPath_barrier h hp z hz _ L hf hh _ V _,
        canonicalStoppedPath_upper h hp z hz _ L hf hh _ hzb V _⟩
    rw [(cappedRawInverse_hasDerivAt p a b ha hb hnoise _
      (physical_image_inside_raw_open_image p a b ha hb hnoise hrange)).deriv,hsource _ hrange]
    change Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p (S t.val))/(p.N:ℝ))=_
    rfl
  have hSum (n : ℕ) : actualRawStoppedDyadicSum T n
      (canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0))
      (fun t V => deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh (lampertiChart p 0) V t.val))=
      actualRawStoppedDyadicSum T n (genericCanonicalHit p v h hp L hf hh)
        (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ))) := by
    funext V
    unfold actualRawStoppedDyadicSum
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
    have hclock : θ=boundedStopClock (genericCanonicalHit p v h hp L hf hh W) T := rfl
    have hsourcePhysical (t : ℝ≥0) : inverseChart p (S t)=genericCanonicalPhysical p v h hp L hf hh W t := rfl
    have hphysical (t : ℝ≥0) : g (S t)=genericCanonicalPhysical p v h hp L hf hh W t := by
      change cappedRawInverse p a b ha hb hnoise (S t)=_
      rw [hsource _ (hrange t)]
      exact hsourcePhysical t
    have hzval : g z=v.val := by
      change cappedRawInverse p a b ha hb hnoise z=v.val
      rw [hsource z ⟨hz,hzb⟩]
      change inverseChart p (lampertiChart p (v.val))=v.val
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
            CurieWeiss.exactDrift p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)) := by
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
          ∫ r in (0:ℝ)..(θ:ℝ),CurieWeiss.exactDrift p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)) := by
      rw [←intervalIntegral.integral_div,←intervalIntegral.integral_add
        (hA.intervalIntegrable (μ:=volume) 0 (θ:ℝ)) (hB.intervalIntegrable (μ:=volume) 0 (θ:ℝ))]
      exact intervalIntegral.integral_congr hgen
    change g (S T)-g z=I W+_+_+_ at hW
    rw [hphysical T,hzval,source_C2_regulator_factor p a b ha hb hnoise] at hW
    rw [←hclock]
    linarith [hW,hcombined]


end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
