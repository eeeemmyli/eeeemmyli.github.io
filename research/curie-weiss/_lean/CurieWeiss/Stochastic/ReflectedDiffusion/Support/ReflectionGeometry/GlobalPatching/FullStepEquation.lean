module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.StepProfiles

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem drift_integral_congr_prefix (f : C(ℝ,ℝ)) (Z P : C(ℝ≥0,ℝ)) (t : ℝ≥0)
    (heq : ∀ r ≤ t, Z r = P r) :
    (∫ r in (0:ℝ)..(t:ℝ), f (Z (Real.toNNReal r))) =
    ∫ r in (0:ℝ)..(t:ℝ), f (P (Real.toNNReal r)) := by
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc (0:ℝ) (t:ℝ) := by simpa only [uIcc_of_le t.coe_nonneg] using hr
  have ht : Real.toNNReal r ≤ t := by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hr'.2
  change f (Z (Real.toNNReal r)) = f (P (Real.toNNReal r))
  rw [heq _ ht]

private theorem drift_integral_congr_shift (f : C(ℝ,ℝ)) (Z P : C(ℝ≥0,ℝ)) (s t : ℝ≥0)
    (heq : ∀ r ≤ t, Z (s+r) = P r) :
    (∫ r in (0:ℝ)..(t:ℝ), f (Z (s+Real.toNNReal r))) =
    ∫ r in (0:ℝ)..(t:ℝ), f (P (Real.toNNReal r)) := by
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc (0:ℝ) (t:ℝ) := by simpa only [uIcc_of_le t.coe_nonneg] using hr
  have ht : Real.toNNReal r ≤ t := by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hr'.2
  change f (Z (s+Real.toNNReal r)) = f (P (Real.toNNReal r))
  rw [heq _ ht]

private theorem prefixDriftInput_eval (s : ℝ≥0) (D : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ))
    (Y : C(Icc 0 s,ℝ)) (q : ℝ≥0) (hq : q ≤ s) :
    prefixDriftInput s D f Y q = D q +
      ∫ r in (0:ℝ)..(q:ℝ), f (horizonExtension s Y (Real.toNNReal r)) := by
  unfold prefixDriftInput
  rw [horizonExtension_apply s _ q ⟨zero_le,hq⟩]
  rfl

private theorem extendedStepInput_reconstruction (s h : ℝ≥0) (D : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ))
    (Y : C(Icc 0 s,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y) :
    extendedStepInput s h D f Y L hf hh hY = driverRestriction (s+h) D +
      horizonPrimitive (s+h) f (extendedStepPath s h D f Y L hf hh hY) := by
  let Z := horizonExtension (s+h) (extendedStepPath s h D f Y L hf hh hY)
  let P := horizonExtension h (stepSolution h s (Y ⟨s,zero_le,le_rfl⟩) D f L hf hh)
  let U := prefixDriftInput s D f Y
  have hpre (q : ℝ≥0) (hq : q ≤ s) :=
    drift_integral_congr_prefix f Z (horizonExtension s Y) q
      (fun r hr => extendedStepPath_prefix s h D f Y L hf hh hY r (hr.trans hq))
  have hnext (r : ℝ≥0) (hr : r ≤ h) :=
    drift_integral_congr_shift f Z P s r
      (fun q hq => extendedStepPath_next s h D f Y L hf hh hY q (hq.trans hr))
  ext t
  have hE : horizonExtension (s+h) (extendedStepInput s h D f Y L hf hh hY) t.val =
      extendedStepInput s h D f Y L hf hh hY t := horizonExtension_apply _ _ _ t.property
  change extendedStepInput s h D f Y L hf hh hY t = D t.val +
    ∫ r in (0:ℝ)..(t.val:ℝ), f (Z (Real.toNNReal r))
  rw [← hE]
  unfold extendedStepInput
  by_cases ht : t.val ≤ s
  · rw [inputConcatenation_left s h U _ (nextDriftInput_seam s h D f Y L hf hh hY) t.val ht]
    rw [prefixDriftInput_eval s D f Y t.val ht, hpre t.val ht]
  · have hst : s ≤ t.val := (lt_of_not_ge ht).le
    let r : ℝ≥0 := t.val-s
    have hr : r ≤ h := (tsub_le_iff_right).mpr (by simpa only [add_comm] using t.property.2)
    have he : s+r=t.val := add_tsub_cancel_of_le hst
    have hright := inputConcatenation_right s h U (nextDriftInput s h D f Y L hf hh)
      (nextDriftInput_seam s h D f Y L hf hh hY) r hr
    rw [he] at hright
    rw [hright]
    have hv := horizonExtension_apply h
      (stepDriver h s (Y ⟨s,zero_le,le_rfl⟩) D + horizonPrimitive h f
        (stepSolution h s (Y ⟨s,zero_le,le_rfl⟩) D f L hf hh)) r ⟨zero_le,hr⟩
    change nextDriftInput s h D f Y L hf hh r = _ at hv
    rw [hv]
    have hs := congrArg (fun Q : C(Icc 0 s,ℝ) => Q ⟨s,zero_le,le_rfl⟩) hY
    change U s+regulator U s=Y ⟨s,zero_le,le_rfl⟩ at hs
    rw [prefixDriftInput_eval s D f Y s le_rfl] at hs
    have hi := drift_integral_split f Z s r
    rw [he,hpre s le_rfl,hnext r hr] at hi
    change (Y ⟨s,zero_le,le_rfl⟩+(D (s+r)-D s)+
      (∫ q in (0:ℝ)..(r:ℝ), f (P (Real.toNNReal q))))-regulator U s = _
    rw [he]
    linarith

private theorem extendedStepPath_fixed (s h : ℝ≥0) (D : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ))
    (Y : C(Icc 0 s,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (hY : horizonPicard s f (driverRestriction s D) Y = Y) :
    horizonPicard (s+h) f (driverRestriction (s+h) D)
      (extendedStepPath s h D f Y L hf hh hY) = extendedStepPath s h D f Y L hf hh hY := by
  unfold horizonPicard
  rw [← extendedStepInput_reconstruction s h D f Y L hf hh hY]
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
