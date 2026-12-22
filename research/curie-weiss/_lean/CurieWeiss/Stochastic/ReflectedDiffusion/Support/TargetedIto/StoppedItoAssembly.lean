module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedItoFiniteIdentity
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedTaylorMeasure
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedTestStochasticLimits
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedDriftRiemannLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedTimeRiemann

/-! Fixed-horizon actual stopped Ito assembly. All four stochastic limits are
produced from actual Brownian finite sums. No Ito/optional-stopping/moment
identity, hit finiteness, or regulator integrability is a premise. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actual_stopped_Ito_fixed_horizon
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (F : ℝ → ℝ) (hFc : Continuous F) (ρ : ℝ) (hρ : 0<ρ)
    (hF : ∀ r∈Icc (-1-ρ) (b+ρ),ContDiffAt ℝ 2 F r) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : C(ℝ≥0,ℝ) => I W) pathLaw ∧
      (∫ W : C(ℝ≥0,ℝ),I W ∂pathLaw)=0 ∧
      TendstoInMeasure pathLaw
        (fun n => actualRawStoppedDyadicSum T n (canonicalEqualityHit h hp z hz f L hf hh b)
          (fun t V => deriv F (canonicalStoppedPath h hp z hz f L hf hh b V t.val)))
        atTop (fun W : C(ℝ≥0,ℝ) => I W) ∧
      ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,
        F (canonicalStoppedPath h hp z hz f L hf hh b W T)-F z=I W+
        (∫ r in (0:ℝ)..(boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) T:ℝ),
          deriv F (canonicalStoppedPath h hp z hz f L hf hh b W (Real.toNNReal r))*
            f (canonicalResponseMap h hp z hz f L hf hh W (Real.toNNReal r)))+
        deriv F (-1)*canonicalCorrection h hp z hz f L hf hh W
          (boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) T)+
        (∫ r in (0:ℝ)..(boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) T:ℝ),
          deriv (deriv F) (canonicalStoppedPath h hp z hz f L hf hh b W (Real.toNNReal r)))/2 := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hF0 : ∀ r∈Icc (-1:ℝ) b,ContDiffAt ℝ 2 F r := by
    intro r hr
    exact hF r ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hF1 : ContinuousOn (deriv F) (Icc (-1:ℝ) b) := by
    intro r hr
    have H : ContDiffAt ℝ 1 (deriv F) r := (hF0 r hr).derivWithin (by norm_num)
    exact H.continuousAt.continuousWithinAt
  have hF2 := ambient_C2_second_derivative_continuousOn F (-1) b hF0
  have hF1collar : ContinuousOn (deriv F) (Icc (-1-ρ) (b+ρ)) := by
    intro r hr
    have H : ContDiffAt ℝ 1 (deriv F) r := (hF r hr).derivWithin (by norm_num)
    exact H.continuousAt.continuousWithinAt
  obtain ⟨I,hII,hI0,hIM⟩ := canonical_stopped_test_integral_limit h hp z hz f L hf hh b hzb (deriv F) hF1 T
  obtain ⟨hQM,hCM⟩ := canonical_stopped_test_quadratic_limits h hp z hz f L hf hh b hzb (deriv (deriv F)) hF2 T
  have hRM := actualStoppedTaylorRemainder_tendstoInMeasure h hp z hz f L hf hh b hzb F hFc ρ hρ hF T
  refine ⟨I,hII,hI0,hIM,?_⟩
  obtain ⟨n₁,hn₁,hIae⟩ := hIM.exists_seq_tendsto_ae
  obtain ⟨n₂,hn₂,hRae⟩ := (hRM.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨n₃,hn₃,hQae⟩ := (hQM.comp (hn₁.tendsto_atTop.comp hn₂.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨n₄,hn₄,hCae⟩ := (hCM.comp (hn₁.tendsto_atTop.comp (hn₂.tendsto_atTop.comp hn₃.tendsto_atTop))).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun n => n₁ (n₂ (n₃ (n₄ n)))
  have hns : Tendsto ns atTop atTop :=
    hn₁.tendsto_atTop.comp (hn₂.tendsto_atTop.comp (hn₃.tendsto_atTop.comp hn₄.tendsto_atTop))
  filter_upwards [hIae,hRae,hQae,hCae] with W hI hR hQ hC
  have hI' := hI.comp (hn₂.tendsto_atTop.comp (hn₃.tendsto_atTop.comp hn₄.tendsto_atTop))
  have hR' := hR.comp (hn₃.tendsto_atTop.comp hn₄.tendsto_atTop)
  have hQ' := hQ.comp hn₄.tendsto_atTop
  let Z := canonicalResponseMap h hp z hz f L hf hh W
  let S := canonicalStoppedPath h hp z hz f L hf hh b W
  let τ := canonicalEqualityHit h hp z hz f L hf hh b W
  let G : C(ℝ≥0,ℝ) := ⟨fun t => F (Z t),hFc.comp Z.continuous⟩
  let H₁ : C(ℝ≥0,ℝ) := ⟨fun t => deriv F (S t),canonical_stopped_test_continuous h hp z hz f L hf hh b hzb (deriv F) hF1 W⟩
  let H₂ : C(ℝ≥0,ℝ) := ⟨fun t => deriv (deriv F) (S t),canonical_stopped_test_continuous h hp z hz f L hf hh b hzb (deriv (deriv F)) hF2 W⟩
  have hD := (actual_stopped_weighted_drift_tendsto h hp z hz f L hf hh W H₁ T τ).comp hns
  have hM := (actual_stopped_time_riemann_tendsto H₂ T τ).comp hns
  have hK := (actualStoppedContactSum_tendsto h hp z hz f L hf hh b hzb (deriv F) ρ hρ hF1collar W T).comp hns
  have hP := (actual_stopped_dyadic_increment_tendsto G T τ).comp hns
  have hG0 : G 0=F z := by
    change F (canonicalResponseMap h hp z hz f L hf hh W 0)=F z
    rw [canonicalResponse_initial]
  rw [hG0] at hP
  have hM' : Tendsto
      (fun n => ∑ i : Fin (2^(ns n)),strictStoppedValue (dyadicLeft T (ns n) i).val τ
        (deriv (deriv F) (S (dyadicLeft T (ns n) i).val))*(dyadicStepWidth T (ns n):ℝ))
      atTop (𝓝 (∫ r in (0:ℝ)..(boundedStopClock τ T:ℝ),H₂ (Real.toNNReal r))) := by
    convert hM using 1
    funext n
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [strictStoppedValue]
    split_ifs <;> first | rfl | simp only [zero_mul]
  have hD' : Tendsto
      (fun n => ∑ i : Fin (2^(ns n)),strictStoppedValue (dyadicLeft T (ns n) i).val τ
        (deriv F (S (dyadicLeft T (ns n) i).val))*
          (canonicalDriftPart h hp z hz f L hf hh W ((dyadicLeft T (ns n) i).val+dyadicStepWidth T (ns n))-
           canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T (ns n) i).val))
      atTop (𝓝 (∫ r in (0:ℝ)..(boundedStopClock τ T:ℝ),H₁ (Real.toNNReal r)*f (Z (Real.toNNReal r)))) := by
    convert hD using 1
    funext n
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [strictStoppedValue]
    split_ifs <;> first | rfl | simp only [zero_mul]
  have hRight := (((hI'.add hD').add hK).add (((hQ'.add hM').add hC).div_const 2)).add hR'
  have hE := fun n => actual_stopped_Ito_finite_identity h hp z hz f L hf hh b F W T (ns n)
  have hEq : (fun n => ∑ i : Fin (2^(ns n)),if ((dyadicLeft T (ns n) i).val:ℝ≥0∞)<τ then
      G ((dyadicLeft T (ns n) i).val+dyadicStepWidth T (ns n))-G (dyadicLeft T (ns n) i).val else 0)=
      (fun n => actualRawStoppedDyadicSum T (ns n) (canonicalEqualityHit h hp z hz f L hf hh b)
        (fun t V => deriv F (canonicalStoppedPath h hp z hz f L hf hh b V t.val)) W+
       (∑ i : Fin (2^(ns n)),strictStoppedValue (dyadicLeft T (ns n) i).val τ
         (deriv F (S (dyadicLeft T (ns n) i).val))*
           (canonicalDriftPart h hp z hz f L hf hh W ((dyadicLeft T (ns n) i).val+dyadicStepWidth T (ns n))-
            canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T (ns n) i).val))+
       actualStoppedContactSum h hp z hz f L hf hh b (deriv F) W T (ns n)+
       (actualRawStoppedDyadicQVSum T (ns n) (canonicalEqualityHit h hp z hz f L hf hh b)
         (fun t V => deriv (deriv F) (canonicalStoppedPath h hp z hz f L hf hh b V t.val)) W+
        (∑ i : Fin (2^(ns n)),strictStoppedValue (dyadicLeft T (ns n) i).val τ
          (deriv (deriv F) (S (dyadicLeft T (ns n) i).val))*(dyadicStepWidth T (ns n):ℝ))+
        actualRawStoppedResponseNoiseCorrection h hp z hz f L hf hh T
          (canonicalEqualityHit h hp z hz f L hf hh b)
          (fun t V => deriv (deriv F) (canonicalStoppedPath h hp z hz f L hf hh b V t.val)) (ns n) W)/2+
       actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T (ns n)) := by
    funext n
    exact hE n
  change Tendsto (fun n => ∑ i : Fin (2^(ns n)),if ((dyadicLeft T (ns n) i).val:ℝ≥0∞)<τ then
      G ((dyadicLeft T (ns n) i).val+dyadicStepWidth T (ns n))-G (dyadicLeft T (ns n) i).val else 0)
    atTop (𝓝 (G (boundedStopClock τ T)-F z)) at hP
  rw [hEq] at hP
  have hout := tendsto_nhds_unique hP hRight
  simpa only [zero_add,add_zero,G,Z,S,H₁,H₂,τ,ContinuousMap.coe_mk,canonicalStoppedPath,canonicalStopClock] using hout

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
