module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ActualUpperTestCollars
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedItoAssembly
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceTransportHelpers

/-! Actual localized source Ito identity for the ORIGINAL global inverse
of the global reflected response, stopped at Phi(0)+m+1 (not at zero).
Every ambient C2 and coefficient identity is produced internally. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def upperCanonicalPhysical (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) : ContinuousPath :=
  ⟨fun t => inverseChart p (canonicalResponseMap h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W t),
    (inverseChart_continuous p).comp (canonicalResponseMap h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W).continuous⟩

private theorem actual_upper_localized_Ito (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) (m : ℕ) :
    let M : ℝ := lampertiChart p 0+(m:ℝ)+1;
    let τ : ContinuousPath → ℝ≥0∞ := canonicalEqualityHit h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh M;
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : ContinuousPath => I W) pathLaw ∧
      (∫ W : ContinuousPath,I W ∂pathLaw)=0 ∧
      TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n τ
          (fun t W => extendedSigma p (upperCanonicalPhysical p v h hp L hf hh W t.val))) atTop
        (fun W : ContinuousPath => I W) ∧
      ∀ᵐ W : ContinuousPath ∂pathLaw,
        upperCanonicalPhysical p v h hp L hf hh W (boundedStopClock (τ W) T)=v.val+
          (∫ r in (0:ℝ)..(boundedStopClock (τ W) T:ℝ),
            extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))+
          Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
            canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
              (transformedDriftMap p) L hf hh W (boundedStopClock (τ W) T)+I W := by
  dsimp only
  let M : ℝ := lampertiChart p 0+(m:ℝ)+1
  let z : ℝ := lampertiChart p v.val
  have hz : -1≤z := (generic_source_initial_chart_bounds p v).1
  have hzb : z≤M := by
    have H := (generic_source_initial_chart_bounds p v).2
    dsimp only [M]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let τ : ContinuousPath → ℝ≥0∞ := canonicalEqualityHit h hp z hz (transformedDriftMap p) L hf hh M
  obtain ⟨a,b,ha,hb,hnoise,η,hη,hGc,hG2,hAgree⟩ := actual_upper_test_compact_collars p
  let g := upperSourceInverse p a b ha hb hnoise
  obtain ⟨I,hInt,hMean,hConv,hIto⟩ := actual_stopped_Ito_fixed_horizon h hp z hz
    (transformedDriftMap p) L hf hh M hzb g hGc η hη (hG2 M) T
  have hSum (n : ℕ) : actualRawStoppedDyadicSum T n τ
      (fun t V => deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh M V t.val))=
      actualRawStoppedDyadicSum T n τ
        (fun t V => extendedSigma p (upperCanonicalPhysical p v h hp L hf hh V t.val)) := by
    funext V
    unfold actualRawStoppedDyadicSum
    apply Finset.sum_congr rfl
    intro k _
    unfold strictStoppedValue
    split_ifs with hactive
    · congr 1
      have hs : canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh M V (dyadicLeft T n k).val=
          canonicalResponseMap h hp z hz (transformedDriftMap p) L hf hh V (dyadicLeft T n k).val :=
        canonicalStoppedPath_before h hp z hz _ L hf hh M V _ hactive.le
      have hbarr := canonicalStoppedPath_barrier h hp z hz _ L hf hh M V (dyadicLeft T n k).val
      have H := upperSourceInverse_noise_match p a b ha hb hnoise _ hbarr
      rw [hs] at H
      change deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh M V
        (dyadicLeft T n k).val)=extendedSigma p (inverseChart p
        (canonicalResponseMap h hp z hz (transformedDriftMap p) L hf hh V (dyadicLeft T n k).val))
      rw [hs]
      exact H
    · simp only [zero_mul]
  refine ⟨I,hInt,hMean,?_,?_⟩
  · change TendstoInMeasure pathLaw
      (fun n => actualRawStoppedDyadicSum T n τ
        (fun t V => extendedSigma p (upperCanonicalPhysical p v h hp L hf hh V t.val)))
      atTop (fun W : ContinuousPath => I W)
    have hConv' : TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n τ
          (fun t V => deriv g (canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh M V t.val)))
        atTop (fun W : ContinuousPath => I W) := hConv
    simpa only [hSum] using hConv'
  · filter_upwards [hIto] with W hW
    let Z := canonicalResponseMap h hp z hz (transformedDriftMap p) L hf hh W
    let S := canonicalStoppedPath h hp z hz (transformedDriftMap p) L hf hh M W
    let θ := boundedStopClock (τ W) T
    have hrange (t : ℝ≥0) : -1≤S t := canonicalStoppedPath_barrier h hp z hz _ L hf hh M W t
    have hphysical : g (S T)=upperCanonicalPhysical p v h hp L hf hh W θ := by
      change upperSourceInverse p a b ha hb hnoise (S T)=_
      rw [upperSourceInverse_agrees p a b ha hb hnoise _ (hrange T)]
      rfl
    have hzval : g z=v.val := by
      change upperSourceInverse p a b ha hb hnoise z=v.val
      rw [upperSourceInverse_agrees p a b ha hb hnoise z hz]
      exact inverseChart_chart p v.val
    have hc1 : ContinuousOn (deriv g) (Icc (-1:ℝ) M) := by
      intro y hy
      have H : ContDiffAt ℝ 1 (deriv g) y :=
        (hG2 M y ⟨by linarith [hy.1],by linarith [hy.2]⟩).derivWithin (by norm_num)
      exact H.continuousAt.continuousWithinAt
    have hc2 := ambient_C2_second_derivative_continuousOn g (-1) M
      (fun y hy => hG2 M y ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    have hA : Continuous (fun r : ℝ => deriv g (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r))) :=
      ((canonical_stopped_test_continuous h hp z hz _ L hf hh M hzb (deriv g) hc1 W).comp continuous_real_toNNReal).mul
        ((transformedDriftMap p).continuous.comp (Z.continuous.comp continuous_real_toNNReal))
    have hB : Continuous (fun r : ℝ => deriv (deriv g) (S (Real.toNNReal r))/2) :=
      ((canonical_stopped_test_continuous h hp z hz _ L hf hh M hzb (deriv (deriv g)) hc2 W).comp continuous_real_toNNReal).div_const 2
    have hθτ : (θ:ℝ≥0∞)≤τ W := by rw [boundedStopClock_coe];exact min_le_right _ _
    have hgen (r : ℝ) (hr : r∈uIcc (0:ℝ) (θ:ℝ)) :
        deriv g (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r))+
          deriv (deriv g) (S (Real.toNNReal r))/2=
          extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)) := by
      rw [uIcc_of_le θ.coe_nonneg] at hr
      have hrθ : Real.toNNReal r≤θ := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      have hrs : (Real.toNNReal r:ℝ≥0∞)≤τ W :=
        (show (Real.toNNReal r:ℝ≥0∞)≤(θ:ℝ≥0∞) by exact_mod_cast hrθ).trans hθτ
      have he := canonicalStoppedPath_before h hp z hz _ L hf hh M W _ hrs
      have H := upperSourceInverse_drift_match p a b ha hb hnoise _ (hrange (Real.toNNReal r))
      rw [he] at H
      rw [he]
      exact H
    have hcombined :
        (∫ r in (0:ℝ)..(θ:ℝ),deriv g (S (Real.toNNReal r))*transformedDriftMap p (Z (Real.toNNReal r)))+
        (∫ r in (0:ℝ)..(θ:ℝ),deriv (deriv g) (S (Real.toNNReal r)))/2=
          ∫ r in (0:ℝ)..(θ:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)) := by
      rw [←intervalIntegral.integral_div,←intervalIntegral.integral_add
        (hA.intervalIntegrable (μ:=volume) 0 (θ:ℝ)) (hB.intervalIntegrable (μ:=volume) 0 (θ:ℝ))]
      exact intervalIntegral.integral_congr hgen
    change g (S T)-g z=I W+_+_+_ at hW
    have hreg : deriv g (-1)=Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ)) :=
      upperSourceInverse_regulator_factor p a b ha hb hnoise
    rw [hphysical,hzval,hreg] at hW
    linarith [hW,hcombined]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
