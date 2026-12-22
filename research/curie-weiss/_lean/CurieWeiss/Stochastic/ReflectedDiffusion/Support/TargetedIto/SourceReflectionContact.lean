module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceSDEFixedHorizon

/-! Actual stopped physical reflection constraints. The factor sigma(-1)
is positive and exact; contact is transferred pathwise from the genuinely
constructed canonical regulator, never postulated as a source assumption. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paper_stopped_regulator_properties (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) :
    Continuous (fun t : ℝ≥0 => paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t)) ∧
    Monotone (fun t : ℝ≥0 => paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t)) ∧
    paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) 0)=0 := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  have hK := paperRegulator_eq_canonical p i h hp L hf hh W
  refine ⟨(paperRegulator p i W).continuous.comp (boundedStopClock_continuous _),?_,?_⟩
  · intro s t hst
    rw [hK]
    exact canonicalCorrection_monotone h hp _ _ _ L hf hh W
      (boundedStopClock_monotone _ hst)
  · rw [boundedStopClock_zero,hK]
    exact canonicalCorrection_initial h hp _ _ _ L hf hh W

private theorem paper_physical_regulator_properties (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) :
    0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ)) ∧
    Continuous (fun t : ℝ≥0 => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t)) ∧
    Monotone (fun t : ℝ≥0 => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t)) ∧
    Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) 0)=0 := by
  have hσ := actual_noise_pos p (-1) (show (-1:ℝ)∈Icc (-1:ℝ) 0 by norm_num)
  obtain ⟨hcont,hmono,hzero⟩ := paper_stopped_regulator_properties p i W
  refine ⟨hσ,continuous_const.mul hcont,?_,?_⟩
  · intro s t hst
    exact mul_le_mul_of_nonneg_left (hmono hst) hσ.le
  · rw [hzero,mul_zero]

private theorem paper_stopped_regulator_contact (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (s t : ℝ≥0) (hst : s≤t)
    (hfree : ∀ r∈Ioc s t,-1<paperStoppedPhysicalMap p i W r) :
    paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t)=
      paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) s) := by
  let τ := paperEqualityHit p i W
  let θ := boundedStopClock τ
  have hstθ : θ s≤θ t := boundedStopClock_monotone τ hst
  by_cases heq : θ s=θ t
  · exact congrArg (paperRegulator p i W) heq.symm
  have hsτ : (s:ℝ≥0∞)≤τ := by
    by_contra hn
    have hτs : τ≤(s:ℝ≥0∞) := (lt_of_not_ge hn).le
    have hτt : τ≤(t:ℝ≥0∞) := hτs.trans (by exact_mod_cast hst)
    have H : θ s=θ t := by
      apply ENNReal.coe_injective
      rw [boundedStopClock_coe,boundedStopClock_coe,min_eq_right hτs,min_eq_right hτt]
    exact heq H
  have hs : θ s=s := boundedStopClock_before τ s hsτ
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  rw [paperRegulator_eq_canonical p i h hp L hf hh W]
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
  have hbar := canonicalResponse_barrier h hp (lampertiChart p (position p i.val))
    (paper_transformed_initial_bounds p i).1 (transformedDriftMap p) L hf hh W r
  rcases lt_or_eq_of_le hbar with H | H
  · exact H
  · exfalso
    rw [paperStoppedPhysicalMap_before p i W r hrτ,
      paperResponseMap_eq_canonical p i h hp L hf hh W,H.symm,inverseChart_left] at hphys
    exact (lt_irrefl (-1:ℝ)) hphys

private theorem paper_physical_regulator_contact (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (s t : ℝ≥0) (hst : s≤t)
    (hfree : ∀ r∈Ioc s t,-1<paperStoppedPhysicalMap p i W r) :
    Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) t)=
    Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
      paperRegulator p i W (boundedStopClock (paperEqualityHit p i W) s) := by
  rw [paper_stopped_regulator_contact p i W s t hst hfree]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
