module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedTaylorRemainder
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ResponseQuadraticLimit

/-! Measurability and actual in-measure vanishing of the strict-stopped Taylor
remainder. Derivatives are evaluated through the actual stopped path when
checking measurability; no off-collar derivative measurability is assumed. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem canonical_stopped_test_eval_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) b)) (t : ℝ≥0) :
    Measurable (fun W : C(ℝ≥0,ℝ) => G (canonicalStoppedPath h hp z hz f L hf hh b W t)) := by
  have hc : Continuous (fun x : Icc (-1) b => G x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hG
  have hx : Measurable (fun W : C(ℝ≥0,ℝ) =>
      (⟨canonicalStoppedPath h hp z hz f L hf hh b W t,
        canonicalStoppedPath_barrier h hp z hz f L hf hh b W t,
        canonicalStoppedPath_upper h hp z hz f L hf hh b hzb W t⟩ : Icc (-1) b)) := by
    apply Measurable.subtype_mk
    exact (ContinuousMap.measurable_eval t).comp
      (canonicalStoppedPath_measurable h hp z hz f L hf hh b hzb)
  exact hc.measurable.comp hx

private theorem actualStoppedTaylorRemainder_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (F : ℝ → ℝ) (hFc : Continuous F)
    (hF : ∀ r∈Icc (-1) b,ContDiffAt ℝ 2 F r) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun W : C(ℝ≥0,ℝ) => actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T n) := by
  have hF1 : ContinuousOn (deriv F) (Icc (-1) b) := by
    intro r hr
    have H : ContDiffAt ℝ 1 (deriv F) r := (hF r hr).derivWithin (by norm_num)
    exact H.continuousAt.continuousWithinAt
  have hF2 := ambient_C2_second_derivative_continuousOn F (-1) b hF
  unfold actualStoppedTaylorRemainder
  apply Finset.measurable_sum
  intro i _
  let s : ℝ≥0 := (dyadicLeft T n i).val
  let t : ℝ≥0 := s+dyadicStepWidth T n
  let Z := canonicalResponseMap h hp z hz f L hf hh
  let S := canonicalStoppedPath h hp z hz f L hf hh b
  have hs : MeasurableSet {W : C(ℝ≥0,ℝ) | (s:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W} :=
    measurableSet_lt measurable_const (canonicalEqualityHit_measurable h hp z hz f L hf hh b hzb)
  have hZs : Measurable (fun W : C(ℝ≥0,ℝ) => Z W s) :=
    (ContinuousMap.measurable_eval s).comp (canonicalResponseMap_measurable h hp z hz f L hf hh)
  have hZt : Measurable (fun W : C(ℝ≥0,ℝ) => Z W t) :=
    (ContinuousMap.measurable_eval t).comp (canonicalResponseMap_measurable h hp z hz f L hf hh)
  have hD := hZt.sub hZs
  have h1 := canonical_stopped_test_eval_measurable h hp z hz f L hf hh b hzb (deriv F) hF1 s
  have h2 := canonical_stopped_test_eval_measurable h hp z hz f L hf hh b hzb (deriv (deriv F)) hF2 s
  have hm : Measurable (fun W : C(ℝ≥0,ℝ) =>
      F (Z W t)-F (Z W s)-deriv F (S W s)*(Z W t-Z W s)-
        deriv (deriv F) (S W s)*(Z W t-Z W s)^2/2) :=
    (((hFc.measurable.comp hZt).sub (hFc.measurable.comp hZs)).sub (h1.mul hD)).sub
      ((h2.mul (hD.pow_const 2)).div_const 2)
  convert Measurable.ite hs hm measurable_const using 1
  funext W
  change (if (s:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
    F (Z W t)-F (Z W s)-deriv F (Z W s)*(Z W t-Z W s)-
      deriv (deriv F) (Z W s)*(Z W t-Z W s)^2/2 else 0)=
    (if (s:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
    F (Z W t)-F (Z W s)-deriv F (S W s)*(Z W t-Z W s)-
      deriv (deriv F) (S W s)*(Z W t-Z W s)^2/2 else 0)
  by_cases H : (s:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W
  · simp only [if_pos H]
    have he : S W s=Z W s := canonicalStoppedPath_before h hp z hz f L hf hh b W s H.le
    rw [he]
  · simp only [if_neg H]

private theorem actualStoppedTaylorRemainder_tendstoInMeasure
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (F : ℝ → ℝ) (hFc : Continuous F) (ρ : ℝ) (hρ : 0<ρ)
    (hF : ∀ r∈Icc (-1-ρ) (b+ρ),ContDiffAt ℝ 2 F r) (T : ℝ≥0) :
    TendstoInMeasure pathLaw
      (fun n W => actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T n) atTop (fun _ => (0:ℝ)) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hF0 : ∀ r∈Icc (-1) b,ContDiffAt ℝ 2 F r := by
    intro r hr
    apply hF r
    constructor <;> linarith [hr.1,hr.2]
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (actualStoppedTaylorRemainder_measurable h hp z hz f L hf hh b hzb F hFc hF0 T n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := ((actualDyadicResponseSquareSum_tendstoInMeasure h hp z hz f L hf hh T).comp
    hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hae] with W hW
  have hidx := hns.tendsto_atTop.comp hms.tendsto_atTop
  have hr := (actualStoppedTaylorRemainder_normalized_tendsto_zero h hp z hz f L hf hh b hzb F ρ hρ hF W T).comp hidx
  have hm := hr.mul ((tendsto_const_nhds (x := (1:ℝ))).add hW)
  have he : (fun n => actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T (ns (ms n)))=
      (fun n => (actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T (ns (ms n))/
        (1+actualDyadicResponseSquareSum h hp z hz f L hf hh W T (ns (ms n))))*
        (1+actualDyadicResponseSquareSum h hp z hz f L hf hh W T (ns (ms n)))) := by
    funext n
    symm
    exact div_mul_cancel₀ _ (ne_of_gt (by
      have hQ : 0≤actualDyadicResponseSquareSum h hp z hz f L hf hh W T (ns (ms n)) :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      linarith))
  rw [he]
  simpa only [zero_mul,Function.comp_def] using hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
