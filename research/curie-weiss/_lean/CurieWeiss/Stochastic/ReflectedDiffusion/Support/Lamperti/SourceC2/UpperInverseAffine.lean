module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.TransformedDrift
import Mathlib.Analysis.Calculus.MeanValue

/-! Identity for the EXISTING global source-projected inverse above zero.
No new inverse or model extension is introduced. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem inverseChart_upper_hasDerivAt (p : Parameters) (y : ℝ)
    (hy : lampertiChart p 0≤y) :
    HasDerivAt (inverseChart p)
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))) y := by
  have hx : 0 ≤ inverseChart p y := by
    have H := (inverseChart_strictMono p).monotone hy
    simpa only [inverseChart_chart] using H
  have H := inverseChart_hasDerivAt p y
  rw [sourceProjection_of_right_le _ hx] at H
  exact H

private theorem inverseChart_upper_affine (p : Parameters) (y : ℝ)
    (hy : lampertiChart p 0≤y) :
    inverseChart p y=Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))*
      (y-lampertiChart p 0) := by
  let σ : ℝ := Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))
  have hlin (r : ℝ) : HasDerivAt (fun z : ℝ => σ*(z-lampertiChart p 0)) σ r := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id r).sub_const (lampertiChart p 0)).const_mul σ
  have H := eq_of_has_deriv_right_eq
    (a := lampertiChart p 0) (b := y) (f := inverseChart p)
    (g := fun z : ℝ => σ*(z-lampertiChart p 0)) (f' := fun _ : ℝ => σ)
    (fun r hr => (inverseChart_upper_hasDerivAt p r hr.1).hasDerivWithinAt)
    (fun r _ => (hlin r).hasDerivWithinAt)
    (inverseChart_continuous p).continuousOn
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    (by simpa only [sub_self,mul_zero] using inverseChart_chart p 0)
  exact H y ⟨hy,le_rfl⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
