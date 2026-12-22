module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ReflectionDifferenceSign
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.BoundedClock

                                                                            
                                                                          
                                                                         
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private def sourceCommonClockPath (X : ContinuousPath) (theta : ℝ≥0∞) : ContinuousPath :=
  X.comp ⟨boundedClock theta, by
    change Continuous (boundedStopClock theta)
    exact boundedStopClock_continuous theta⟩

private theorem source_common_clock_eval (X : ContinuousPath) (theta : ℝ≥0∞) (t : ℝ≥0) :
    sourceCommonClockPath X theta t=X (boundedClock theta t) := rfl

private theorem source_common_clock_initial (R : ContinuousPath) (theta : ℝ≥0∞)
    (hzero : R 0=0) : sourceCommonClockPath R theta 0=0 := by
  change R (boundedStopClock theta 0)=0
  rw [boundedStopClock_zero,hzero]

private theorem source_common_clock_monotone (R : ContinuousPath) (theta : ℝ≥0∞)
    (hmono : Monotone R) : Monotone (sourceCommonClockPath R theta) := by
  intro s t hst
  exact hmono (boundedStopClock_monotone theta hst)

private theorem source_common_clock_lower (X : ContinuousPath) (theta : ℝ≥0∞)
    (hbar : ∀ t,-1≤X t) : ∀ t,-1≤sourceCommonClockPath X theta t :=
  fun t => hbar (boundedClock theta t)

private theorem source_common_clock_contact (X R : ContinuousPath) (theta : ℝ≥0∞)
    (hcontact : ∀ s t : ℝ≥0,s≤t →
      (∀ r∈Ioc s t,-1<X r) → R s=R t) :
    ∀ s t : ℝ≥0,s≤t →
      (∀ r∈Ioc s t,-1<sourceCommonClockPath X theta r) →
      sourceCommonClockPath R theta s=sourceCommonClockPath R theta t := by
  intro s t hst hfree
  by_cases htop : theta=∞
  · subst theta
    simp only [sourceCommonClockPath,ContinuousMap.comp_apply] at hfree ⊢
    change R (boundedStopClock ∞ s)=R (boundedStopClock ∞ t)
    simp only [boundedStopClock_top]
    apply hcontact s t hst
    intro r hr
    have h := hfree r hr
    change -1<X (boundedClock ∞ r) at h
    rw [show boundedClock ∞ r=r from boundedStopClock_top r] at h
    exact h
  · let q := theta.toNNReal
    have hq : (q:ℝ≥0∞)=theta := ENNReal.coe_toNNReal htop
    have hclock (r : ℝ≥0) : boundedClock theta r=min r q := by
      change boundedStopClock theta r=min r q
      rw [←hq,boundedStopClock_of_coe]
    change R (boundedClock theta s)=R (boundedClock theta t)
    rw [hclock,hclock]
    by_cases hqs : q≤s
    · rw [min_eq_right hqs,min_eq_right (hqs.trans hst)]
    · have hsq : s≤q := (lt_of_not_ge hqs).le
      rw [min_eq_left hsq]
      apply hcontact s (min t q) (le_min hst hsq)
      intro r hr
      have hrt : r≤t := hr.2.trans (min_le_left _ _)
      have hrq : r≤q := hr.2.trans (min_le_right _ _)
      have h := hfree r ⟨hr.1,hrt⟩
      change -1<X (boundedClock theta r) at h
      simpa only [hclock r,min_eq_left hrq] using h

/-! The clock theta is allowed to be arbitrary here: its measurability and
stopping-time status are not needed for the pathwise regulator sign. They
are separate prerequisites of later stochastic-integral identities. -/
private theorem stopped_source_common_clock_reflection_difference_sign
    {Ω : Type*} [MeasurableSpace Ω] (p : CurieWeiss.Physical.Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hA : IsStoppedSourceSolution p v μ F W X R I)
    (hB : IsStoppedSourceSolution p v μ F W Y S J)
    (theta : Ω → ℝ≥0∞) (T : ℝ≥0) :
    ∀ᵐ ω : Ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      sourceReflectionDifferenceSum
        (sourceCommonClockPath (X ω) (theta ω))
        (sourceCommonClockPath (Y ω) (theta ω))
        (sourceCommonClockPath (R ω) (theta ω))
        (sourceCommonClockPath (S ω) (theta ω)) T n<ε := by
  filter_upwards [hA.physical,hB.physical,hA.regulatorInitial,hB.regulatorInitial,
    hA.regulatorMonotone,hB.regulatorMonotone,hA.regulatorContact,hB.regulatorContact]
    with ω hX hY hR0 hS0 hR hS hRc hSc
  apply source_reflection_difference_limsup_nonpos
    (sourceCommonClockPath (X ω) (theta ω)) (sourceCommonClockPath (Y ω) (theta ω))
    (sourceCommonClockPath (R ω) (theta ω)) (sourceCommonClockPath (S ω) (theta ω))
    (source_common_clock_lower (X ω) (theta ω) (fun t => (hX t).1))
    (source_common_clock_lower (Y ω) (theta ω) (fun t => (hY t).1))
    (source_common_clock_initial (R ω) (theta ω) hR0)
    (source_common_clock_initial (S ω) (theta ω) hS0)
    (source_common_clock_monotone (R ω) (theta ω) hR)
    (source_common_clock_monotone (S ω) (theta ω) hS)
  · intro s t hst hfree
    exact (source_common_clock_contact (X ω) (R ω) (theta ω) hRc s t hst hfree).symm
  · intro s t hst hfree
    exact (source_common_clock_contact (Y ω) (S ω) (theta ω) hSc s t hst hfree).symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
