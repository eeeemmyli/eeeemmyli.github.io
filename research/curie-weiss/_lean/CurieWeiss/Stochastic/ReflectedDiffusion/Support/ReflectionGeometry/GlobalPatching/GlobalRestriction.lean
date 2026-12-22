module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.GlobalCurve

/-! Restriction of an actual global reflection equation to any finite
horizon. The generic candidate-equation premise is consumed for uniqueness;
the constructed global curve discharges it unconditionally in the final lemma. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def curveDriftInput (D Z : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => D t + ∫ r in (0:ℝ)..(t:ℝ),f (Z (Real.toNNReal r)),
    D.continuous.add ((intervalIntegral.differentiable_integral_of_continuous
      (f.continuous.comp (Z.continuous.comp continuous_real_toNNReal))).continuous.comp
        NNReal.continuous_coe)⟩

private theorem curveDriftInput_restriction (D Z : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ))
    (T q : ℝ≥0) (hq : q≤T) :
    curveDriftInput D Z f q = prefixDriftInput T D f (driverRestriction T Z) q := by
  rw [prefixDriftInput_eval T D f (driverRestriction T Z) q hq]
  change D q+(∫ r in (0:ℝ)..(q:ℝ),f (Z (Real.toNNReal r))) = _
  congr 1
  apply drift_integral_congr_prefix
  intro r hr
  rw [horizonExtension_apply T _ r ⟨zero_le,hr.trans hq⟩]
  rfl

private theorem global_equation_restriction (D Z : C(ℝ≥0,ℝ)) (f : C(ℝ,ℝ))
    (hZ : ∀ t, Z t=curveDriftInput D Z f t+regulator (curveDriftInput D Z f) t)
    (T : ℝ≥0) :
    horizonPicard T f (driverRestriction T D) (driverRestriction T Z)=driverRestriction T Z := by
  let U := prefixDriftInput T D f (driverRestriction T Z)
  let G := curveDriftInput D Z f
  ext t
  have H := reflection_uniform_lipschitz G U t.val 0 le_rfl (by
    intro r hr
    rw [curveDriftInput_restriction D Z f T r (hr.2.trans t.property.2),sub_self,abs_zero])
  have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (show |(G t.val+regulator G t.val)-(U t.val+regulator U t.val)|≤0 by
      simpa only [mul_zero] using H) (abs_nonneg _)))
  change U t.val+regulator U t.val=Z t.val
  exact he.symm.trans (hZ t.val).symm

private theorem globalReflectedCurve_finite_fixed (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    horizonPicard T f (driverRestriction T D)
      (driverRestriction T (globalReflectedCurve h hpos D hD f L hf hh)) =
      driverRestriction T (globalReflectedCurve h hpos D hD f L hf hh) := by
  apply global_equation_restriction
  intro t
  exact globalReflectedCurve_equation h hpos D hD f L hf hh t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
