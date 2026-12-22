module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.FiniteUniqueness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.GlobalRestriction

set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem globalReflectedCurve_unique (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (Z : C(ℝ≥0,ℝ))
    (hZ : ∀ t, Z t=curveDriftInput D Z f t+regulator (curveDriftInput D Z f) t) :
    Z=globalReflectedCurve h hpos D hD f L hf hh := by
  ext t
  have H := finite_reflected_fixed_unique t h hpos D hD f L hf hh
    (driverRestriction t Z) (driverRestriction t (globalReflectedCurve h hpos D hD f L hf hh))
    (global_equation_restriction D Z f hZ t)
    (globalReflectedCurve_finite_fixed h hpos D hD f L hf hh t)
  exact congrArg (fun Q : C(Icc 0 t,ℝ) => Q ⟨t,zero_le,le_rfl⟩) H

private theorem globalReflectedCurve_prefix_causality (h : ℝ≥0) (hpos : 0<h)
    (D E : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (hE : -1≤E 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0)
    (hDE : ∀ r≤T,D r=E r) :
    driverRestriction T (globalReflectedCurve h hpos D hD f L hf hh)=
      driverRestriction T (globalReflectedCurve h hpos E hE f L hf hh) := by
  have hdr : driverRestriction T D=driverRestriction T E := by
    ext r
    exact hDE r.val r.property.2
  have hX := globalReflectedCurve_finite_fixed h hpos D hD f L hf hh T
  have hY := globalReflectedCurve_finite_fixed h hpos E hE f L hf hh T
  rw [← hdr] at hY
  exact finite_reflected_fixed_unique T h hpos D hD f L hf hh _ _ hX hY

private theorem globalReflectedCurve_auxiliary_step_independent
    (h k : ℝ≥0) (hp : 0<h) (kp : 0<k)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L M : ℝ≥0)
    (hf : LipschitzWith L f) (hg : LipschitzWith M f)
    (hh : 2*(L*h)<1) (hk : 2*(M*k)<1) :
    globalReflectedCurve k kp D hD f M hg hk=globalReflectedCurve h hp D hD f L hf hh := by
  apply globalReflectedCurve_unique
  intro t
  exact globalReflectedCurve_equation k kp D hD f M hg hk t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
