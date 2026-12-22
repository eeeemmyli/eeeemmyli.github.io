module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericContinuousResidual
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceReflectionContact

/-! Actual all-v physical reflection constraints, with the exact positive
factor sigma(-1) and genuine stopped-clock contact geometry. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private theorem genericPhysicalCorrection_initial (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) :
    genericPhysicalCorrection p v h hp L hf hh W 0=0 := by
  change Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
    canonicalCorrection h hp _ _ _ L hf hh W (boundedStopClock (genericCanonicalHit p v h hp L hf hh W) 0)=0
  rw [boundedStopClock_zero,canonicalCorrection_initial,mul_zero]

private theorem genericPhysicalCorrection_monotone (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (W : ContinuousPath) :
    Monotone (genericPhysicalCorrection p v h hp L hf hh W) := by
  intro s t hst
  apply mul_le_mul_of_nonneg_left
    (canonicalCorrection_monotone h hp _ _ _ L hf hh W
      (boundedStopClock_monotone (genericCanonicalHit p v h hp L hf hh W) hst))
  exact Real.sqrt_nonneg _

private theorem genericPhysicalCorrection_contact (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) (s t : ℝ≥0) (hst : s≤t)
    (hfree : ∀ r∈Ioc s t,-1<genericCanonicalPhysical p v h hp L hf hh W r) :
    genericPhysicalCorrection p v h hp L hf hh W t=genericPhysicalCorrection p v h hp L hf hh W s := by
  let τ := genericCanonicalHit p v h hp L hf hh W
  let θ := boundedStopClock τ
  have hstθ : θ s≤θ t := boundedStopClock_monotone τ hst
  have hK : canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
      (transformedDriftMap p) L hf hh W (θ t)=
      canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
        (transformedDriftMap p) L hf hh W (θ s) := by
    by_cases heq : θ s=θ t
    · exact congrArg (canonicalCorrection h hp _ _ _ L hf hh W) heq.symm
    have hsτ : (s:ℝ≥0∞)≤τ := by
      by_contra hn
      have hτs : τ≤(s:ℝ≥0∞) := (lt_of_not_ge hn).le
      have hτt : τ≤(t:ℝ≥0∞) := hτs.trans (by exact_mod_cast hst)
      have H : θ s=θ t := by
        apply ENNReal.coe_injective
        rw [boundedStopClock_coe,boundedStopClock_coe,min_eq_right hτs,min_eq_right hτt]
      exact heq H
    have hs : θ s=s := boundedStopClock_before τ s hsτ
    apply canonicalCorrection_contact h hp _ _ _ L hf hh W (θ s) (θ t) hstθ
    intro r hr
    have hsr : s<r := by
      have H := hr.1
      rw [hs] at H
      exact H
    have hrt : r≤t := hr.2.trans (boundedStopClock_le τ t)
    have hphys := hfree r ⟨hsr,hrt⟩
    have hrτ : (r:ℝ≥0∞)≤τ := by
      have H : (r:ℝ≥0∞)≤(θ t:ℝ≥0∞) := by exact_mod_cast hr.2
      apply H.trans
      rw [boundedStopClock_coe]
      exact min_le_right _ _
    have hbar := canonicalResponse_barrier h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W r
    rcases lt_or_eq_of_le hbar with H | H
    · exact H
    · exfalso
      change (-1 : ℝ) < inverseChart p (canonicalStoppedPath h hp _ _ _ L hf hh _ W r) at hphys
      rw [canonicalStoppedPath_before h hp _ _ _ L hf hh _ W r hrτ,H.symm,inverseChart_left] at hphys
      exact (lt_irrefl (-1:ℝ)) hphys
  change Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
    canonicalCorrection h hp _ _ _ L hf hh W (θ t)=_
  rw [hK]
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
