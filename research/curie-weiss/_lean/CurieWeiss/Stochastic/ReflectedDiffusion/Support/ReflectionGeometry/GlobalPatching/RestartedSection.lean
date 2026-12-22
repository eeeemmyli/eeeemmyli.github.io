module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.FullStepEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.RegulatorRestart

/-! A section of ANY actual finite-horizon fixed path solves the correctly
restarted local equation. This derives the local equation from the original
one and exact integral/regulator identities, for finite-horizon uniqueness. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def sectionPath (s h T : ℝ≥0) (hST : s+h≤T) (Y : C(Icc 0 T,ℝ)) : C(Icc 0 h,ℝ) :=
  Y.comp ⟨fun r => ⟨s+r.val,zero_le,
    (show s+r.val≤s+h from add_le_add le_rfl r.property.2).trans hST⟩,by fun_prop⟩

private theorem section_restart_input (s h T : ℝ≥0) (hST : s+h≤T)
    (D : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ)) (Y : C(Icc 0 T,ℝ))
    (hY : horizonPicard T f (driverRestriction T D) Y = Y) (q : ℝ≥0) (hq : q≤h) :
    restartInput (prefixDriftInput T D f Y) s q =
      horizonExtension h (stepDriver h s
        (Y ⟨s,zero_le,(le_add_of_nonneg_right zero_le).trans hST⟩) D +
          horizonPrimitive h f (sectionPath s h T hST Y)) q := by
  have hsT : s≤T := (le_add_of_nonneg_right zero_le).trans hST
  have hsqT : s+q≤T := (show s+q≤s+h from add_le_add le_rfl hq).trans hST
  let Z := horizonExtension T Y
  let P := horizonExtension h (sectionPath s h T hST Y)
  have hshift : (∫ r in (0:ℝ)..(q:ℝ),f (Z (s+Real.toNNReal r))) =
      ∫ r in (0:ℝ)..(q:ℝ),f (P (Real.toNNReal r)) := by
    apply drift_integral_congr_shift
    intro r hr
    have hrh : r≤h := hr.trans hq
    rw [horizonExtension_apply T Y (s+r)
      ⟨zero_le,(show s+r≤s+h from add_le_add le_rfl hrh).trans hST⟩,
      horizonExtension_apply h _ r ⟨zero_le,hrh⟩]
    rfl
  have hsplit := drift_integral_split f Z s q
  rw [hshift] at hsplit
  have hseam := congrArg (fun Q : C(Icc 0 T,ℝ) => Q ⟨s,zero_le,hsT⟩) hY
  change prefixDriftInput T D f Y s + regulator (prefixDriftInput T D f Y) s =
    Y ⟨s,zero_le,hsT⟩ at hseam
  rw [prefixDriftInput_eval T D f Y s hsT] at hseam
  change prefixDriftInput T D f Y (s+q)+regulator (prefixDriftInput T D f Y) s = _
  rw [prefixDriftInput_eval T D f Y (s+q) hsqT,
    horizonExtension_apply h _ q ⟨zero_le,hq⟩]
  change (D (s+q)+(∫ r in (0:ℝ)..((s+q:ℝ≥0):ℝ),f (Z (Real.toNNReal r))))+
    regulator (prefixDriftInput T D f Y) s =
    (Y ⟨s,zero_le,hsT⟩+(D (s+q)-D s))+
      (∫ r in (0:ℝ)..(q:ℝ),f (P (Real.toNNReal r)))
  linarith

private theorem sectionPath_fixed (s h T : ℝ≥0) (hST : s+h≤T)
    (D : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ)) (Y : C(Icc 0 T,ℝ))
    (hY : horizonPicard T f (driverRestriction T D) Y = Y) :
    horizonPicard h f (stepDriver h s
      (Y ⟨s,zero_le,(le_add_of_nonneg_right zero_le).trans hST⟩) D)
      (sectionPath s h T hST Y) = sectionPath s h T hST Y := by
  let U := prefixDriftInput T D f Y
  let V := horizonExtension h (stepDriver h s
    (Y ⟨s,zero_le,(le_add_of_nonneg_right zero_le).trans hST⟩) D +
      horizonPrimitive h f (sectionPath s h T hST Y))
  ext t
  have H := reflection_uniform_lipschitz (restartInput U s) V t.val 0 le_rfl (by
    intro r hr
    rw [section_restart_input s h T hST D f Y hY r (hr.2.trans t.property.2),sub_self,abs_zero])
  have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (show |(restartInput U s t.val+regulator (restartInput U s) t.val)-
      (V t.val+regulator V t.val)|≤0 by simpa only [mul_zero] using H) (abs_nonneg _)))
  rw [reflection_restart] at he
  have htT : s+t.val≤T := (show s+t.val≤s+h from add_le_add le_rfl t.property.2).trans hST
  have hp := congrArg (fun Q : C(Icc 0 T,ℝ) => Q ⟨s+t.val,zero_le,htT⟩) hY
  change U (s+t.val)+regulator U (s+t.val)=Y ⟨s+t.val,zero_le,htT⟩ at hp
  change V t.val+regulator V t.val=Y ⟨s+t.val,zero_le,htT⟩
  exact he.symm.trans hp

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
