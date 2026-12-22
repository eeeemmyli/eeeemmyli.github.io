module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.HorizonPicard

/-! Private exact compact-horizon restriction and causality of the literal
reflection, drift primitive and Picard map. No selected solver or new
stochastic interface is introduced. -/
set_option autoImplicit false
open Set Function MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def horizonRestriction (S T : ℝ≥0) (hST : S ≤ T)
    (Y : C(Icc 0 T, ℝ)) : C(Icc 0 S, ℝ) :=
  Y.comp ⟨fun t => ⟨t.val, ⟨t.property.1, t.property.2.trans hST⟩⟩, by fun_prop⟩

private theorem horizonRestriction_add (S T : ℝ≥0) (hST : S ≤ T)
    (Y Z : C(Icc 0 T, ℝ)) :
    horizonRestriction S T hST (Y+Z) =
      horizonRestriction S T hST Y + horizonRestriction S T hST Z := by
  ext t
  rfl

private theorem horizonExtension_restriction_agree (S T : ℝ≥0) (hST : S ≤ T)
    (Y : C(Icc 0 T, ℝ)) (r : ℝ≥0) (hr : r ∈ Icc 0 S) :
    horizonExtension S (horizonRestriction S T hST Y) r = horizonExtension T Y r := by
  rw [horizonExtension_apply S _ r hr,
    horizonExtension_apply T Y r ⟨hr.1, hr.2.trans hST⟩]
  rfl

private theorem horizonReflection_restriction (S T : ℝ≥0) (hST : S ≤ T)
    (Y : C(Icc 0 T, ℝ)) :
    horizonRestriction S T hST (horizonReflection T Y) =
      horizonReflection S (horizonRestriction S T hST Y) := by
  ext t
  have hb := reflection_uniform_lipschitz
    (horizonExtension S (horizonRestriction S T hST Y)) (horizonExtension T Y)
    t.val 0 le_rfl (by
      intro r hr
      rw [horizonExtension_restriction_agree S T hST Y r
        ⟨hr.1, hr.2.trans t.property.2⟩, sub_self, abs_zero])
  have hz : |(horizonExtension S (horizonRestriction S T hST Y) t.val +
      regulator (horizonExtension S (horizonRestriction S T hST Y)) t.val) -
      (horizonExtension T Y t.val + regulator (horizonExtension T Y) t.val)| ≤ 0 := by
    simpa only [mul_zero] using hb
  have heq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
  exact heq.symm

private theorem horizonPrimitive_restriction (S T : ℝ≥0) (hST : S ≤ T)
    (f : C(ℝ, ℝ)) (Y : C(Icc 0 T, ℝ)) :
    horizonRestriction S T hST (horizonPrimitive T f Y) =
      horizonPrimitive S f (horizonRestriction S T hST Y) := by
  ext t
  change (∫ r in (0 : ℝ)..(t.val : ℝ), f (horizonExtension T Y (Real.toNNReal r))) =
    ∫ r in (0 : ℝ)..(t.val : ℝ),
      f (horizonExtension S (horizonRestriction S T hST Y) (Real.toNNReal r))
  apply intervalIntegral.integral_congr
  intro r hr
  change f (horizonExtension T Y (Real.toNNReal r)) =
    f (horizonExtension S (horizonRestriction S T hST Y) (Real.toNNReal r))
  have hr' : r ∈ Icc (0 : ℝ) (t.val : ℝ) := by
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ (t.val : ℝ) from t.val.property)] using hr
  have hrt : r ≤ (t.val : ℝ) := hr'.2
  have hrnn : Real.toNNReal r ≤ t.val := by
    simpa using Real.toNNReal_mono hrt
  rw [horizonExtension_restriction_agree S T hST Y (Real.toNNReal r)
    ⟨zero_le, hrnn.trans t.property.2⟩]

private theorem horizonPicard_restriction (S T : ℝ≥0) (hST : S ≤ T)
    (f : C(ℝ, ℝ)) (W Y : C(Icc 0 T, ℝ)) :
    horizonRestriction S T hST (horizonPicard T f W Y) =
      horizonPicard S f (horizonRestriction S T hST W) (horizonRestriction S T hST Y) := by
  change horizonRestriction S T hST (horizonReflection T (W + horizonPrimitive T f Y)) = _
  rw [horizonReflection_restriction, horizonRestriction_add, horizonPrimitive_restriction]
  rfl

private theorem horizonPicard_fixed_restriction (S T : ℝ≥0) (hST : S ≤ T)
    (f : C(ℝ, ℝ)) (W Y : C(Icc 0 T, ℝ)) (hY : horizonPicard T f W Y = Y) :
    horizonPicard S f (horizonRestriction S T hST W) (horizonRestriction S T hST Y) =
      horizonRestriction S T hST Y := by
  rw [← horizonPicard_restriction, hY]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
