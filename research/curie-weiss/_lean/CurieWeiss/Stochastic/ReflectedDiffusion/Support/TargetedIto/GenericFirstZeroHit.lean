module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.EqualityHit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.MaximumProfile
import Mathlib.Probability.Process.Stopping

/-! Actual closed equality hitting for ANY adapted continuous path process.
No initial-state condition, completed/right-continuous filtration, whole-path
measurability assumption, or probability law is needed. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem generic_firstZeroHit_le_iff (X : ContinuousPath) (T : ℝ≥0) :
    firstZeroHit X≤(T:ℝ≥0∞) ↔ ∃ r : ℝ≥0,r≤T ∧ X r=0 := by
  change equalityHit X 0≤(T:ℝ≥0∞) ↔ _
  exact equalityHit_le_iff X 0 T

private theorem generic_firstZeroHit_attained (X : ContinuousPath) (hfin : firstZeroHit X≠∞) :
    ∃ r : ℝ≥0,firstZeroHit X=(r:ℝ≥0∞) ∧ X r=0 ∧ ∀ q : ℝ≥0,X q=0 → r≤q := by
  change ∃ r : ℝ≥0,equalityHit X 0=(r:ℝ≥0∞) ∧ X r=0 ∧ ∀ q : ℝ≥0,X q=0 → r≤q
  exact equalityHit_attained X 0 hfin

private theorem generic_firstZeroHit_eq_top_iff (X : ContinuousPath) :
    firstZeroHit X=∞ ↔ ∀ r : ℝ≥0,X r≠0 := by
  change equalityHit X 0=∞ ↔ _
  exact equalityHit_eq_top_iff X 0

private theorem generic_continuous_path_measurable_of_adapted
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : Ω → ContinuousPath) (hX : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)) :
    Measurable X := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (hX t).mono (F.le t) le_rfl

private theorem generic_firstZeroHit_isStoppingTime
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : Ω → ContinuousPath) (hX : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)) :
    IsStoppingTime F (fun ω : Ω => firstZeroHit (X ω)) := by
  intro T
  let Q (ω : Ω) : ContinuousPath := ⟨fun r => -|X ω r|,(X ω).continuous.abs.neg⟩
  have hEval (r : Icc (0:ℝ≥0) T) : Measurable[F T] (fun ω : Ω => -|X ω r.val|) := by
    have hm : Measurable[F T] (fun ω : Ω => X ω r.val) :=
      (hX r.val).mono (F.mono r.property.2) le_rfl
    exact (show Measurable (fun x : ℝ => -|x|) from continuous_abs.neg.measurable).comp hm
  have hPrefix : Measurable[F T] (fun ω : Ω => driverRestriction T (Q ω)) := by
    letI : MeasurableSpace Ω := F T
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    exact hEval r
  have hEvent : {ω : Ω | firstZeroHit (X ω)≤(T:ℝ≥0∞)}=
      {ω : Ω | (0:ℝ)≤compactMaximum T (driverRestriction T (Q ω))} := by
    ext ω
    change (firstZeroHit (X ω)≤(T:ℝ≥0∞)) ↔ _
    rw [generic_firstZeroHit_le_iff]
    have hQ0 : Q ω 0≤0 := neg_nonpos.mpr (abs_nonneg _)
    have hMax := continuous_equality_hit_iff_maximum (Q ω) 0 hQ0 T
    have hEq : (∃ r : ℝ≥0,r≤T ∧ X ω r=0) ↔ ∃ r : ℝ≥0,r≤T ∧ Q ω r=0 := by
      simp only [Q,ContinuousMap.coe_mk,neg_eq_zero,abs_eq_zero]
    exact hEq.trans hMax
  change MeasurableSet[F T] {ω : Ω | firstZeroHit (X ω)≤(T:ℝ≥0∞)}
  rw [hEvent]
  exact measurableSet_le measurable_const ((compactMaximum_lipschitz T).continuous.measurable.comp hPrefix)

private theorem generic_firstZeroHit_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : Ω → ContinuousPath) (hX : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)) :
    Measurable (fun ω : Ω => firstZeroHit (X ω)) :=
  (generic_firstZeroHit_isStoppingTime F X hX).measurable'

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
