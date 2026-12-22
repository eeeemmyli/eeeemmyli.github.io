module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.StepConcatenation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.ReflectionConcatenation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.DriftAdditivity

/-! Actual source-step profiles. The only fixed-point premise is the
PREVIOUS solved prefix, a genuine induction invariant. The extended path is
the actual reflection of the explicitly concatenated unreflected input. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def driverRestriction (s : ℝ≥0) (D : C(ℝ≥0, ℝ)) : C(Icc 0 s, ℝ) :=
  ⟨fun t => D t.val, by fun_prop⟩

private def prefixDriftInput (s : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) : C(ℝ≥0, ℝ) :=
  horizonExtension s (driverRestriction s D + horizonPrimitive s f Y)

private def nextDriftInput (s h : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    C(ℝ≥0, ℝ) :=
  horizonExtension h (stepDriver h s (Y ⟨s,zero_le,le_rfl⟩) D +
    horizonPrimitive h f (stepSolution h s (Y ⟨s,zero_le,le_rfl⟩) D f L hf hh))

private theorem nextDriftInput_seam (s h : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y) :
    nextDriftInput s h D f Y L hf hh 0 =
      prefixDriftInput s D f Y s + regulator (prefixDriftInput s D f Y) s := by
  have H := congrArg (fun Q : C(Icc 0 s, ℝ) => Q ⟨s,zero_le,le_rfl⟩) hY
  change prefixDriftInput s D f Y s + regulator (prefixDriftInput s D f Y) s =
    Y ⟨s,zero_le,le_rfl⟩ at H
  rw [H]
  unfold nextDriftInput
  rw [horizonExtension_apply h _ 0 (by simp)]
  change stepDriver h s (Y ⟨s,zero_le,le_rfl⟩) D ⟨0,by simp⟩ +
    horizonPrimitive h f _ ⟨0,by simp⟩ = _
  rw [stepDriver_initial,horizonPrimitive_initial,add_zero]

private def extendedStepInput (s h : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y) : C(Icc 0 (s+h), ℝ) :=
  inputConcatenation s h (prefixDriftInput s D f Y) (nextDriftInput s h D f Y L hf hh)
    (nextDriftInput_seam s h D f Y L hf hh hY)

private def extendedStepPath (s h : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y) : C(Icc 0 (s+h), ℝ) :=
  horizonReflection (s+h) (extendedStepInput s h D f Y L hf hh hY)

private theorem extendedStepPath_prefix (s h : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y)
    (q : ℝ≥0) (hq : q ≤ s) :
    horizonExtension (s+h) (extendedStepPath s h D f Y L hf hh hY) q =
      horizonExtension s Y q := by
  let U := prefixDriftInput s D f Y
  let V := nextDriftInput s h D f Y L hf hh
  let E := horizonExtension (s+h) (extendedStepInput s h D f Y L hf hh hY)
  have hagree : ∀ r ∈ Icc 0 q, E r = U r := by
    intro r hr
    exact inputConcatenation_left s h U V (nextDriftInput_seam s h D f Y L hf hh hY)
      r (hr.2.trans hq)
  have H := reflection_uniform_lipschitz E U q 0 le_rfl (by
    intro r hr
    rw [hagree r hr,sub_self,abs_zero])
  have he := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (show |(E q+regulator E q)-(U q+regulator U q)|≤0 by
      simpa only [mul_zero] using H) (abs_nonneg _)))
  rw [horizonExtension_apply (s+h) _ q ⟨zero_le,hq.trans (le_add_of_nonneg_right zero_le)⟩,
    horizonExtension_apply s Y q ⟨zero_le,hq⟩]
  change E q+regulator E q = Y ⟨q,zero_le,hq⟩
  rw [he]
  exact congrArg (fun Q : C(Icc 0 s, ℝ) => Q ⟨q,zero_le,hq⟩) hY

private theorem extendedStepPath_next (s h : ℝ≥0) (D : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 s, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y)
    (r : ℝ≥0) (hr : r ≤ h) :
    horizonExtension (s+h) (extendedStepPath s h D f Y L hf hh hY) (s+r) =
      horizonExtension h (stepSolution h s (Y ⟨s,zero_le,le_rfl⟩) D f L hf hh) r := by
  have H := inputConcatenation_reflection_right s h (prefixDriftInput s D f Y)
    (nextDriftInput s h D f Y L hf hh) (nextDriftInput_seam s h D f Y L hf hh hY) r hr
  rw [horizonExtension_apply (s+h) _ (s+r) ⟨zero_le,by simpa only [add_comm] using add_le_add_left hr s⟩,
    horizonExtension_apply h _ r ⟨zero_le,hr⟩]
  change horizonExtension (s+h) (extendedStepInput s h D f Y L hf hh hY) (s+r) +
    regulator (horizonExtension (s+h) (extendedStepInput s h D f Y L hf hh hY)) (s+r) = _
  unfold extendedStepInput
  rw [H]
  exact congrArg (fun Q : C(Icc 0 h, ℝ) => Q ⟨r,zero_le,hr⟩)
    (stepSolution_characterization h s (Y ⟨s,zero_le,le_rfl⟩) D f L hf hh).1

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
