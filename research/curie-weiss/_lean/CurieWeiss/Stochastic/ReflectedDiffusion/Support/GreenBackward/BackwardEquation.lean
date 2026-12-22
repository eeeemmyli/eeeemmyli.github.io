module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.OuterPrimitive

/-! Exact finite-N backward ODE with generator B d/dx + (a/N) d2/dx2.
There is no probabilistic representation or stopping hypothesis in this calculus. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
noncomputable section

private theorem actualGreen_scale_density_cancel (p : Parameters) (x : ℝ) :
    Real.exp ((p.N : ℝ)*CurieWeiss.exactPotential p.N (beta p) x) * actualGreenDensity p x =
      (CurieWeiss.exactAmplitude p.N (beta p) x)⁻¹ := by
  unfold actualGreenDensity
  calc
    _ = (CurieWeiss.exactAmplitude p.N (beta p) x)⁻¹ *
        (Real.exp ((p.N : ℝ)*CurieWeiss.exactPotential p.N (beta p) x) *
          Real.exp (-((p.N : ℝ)*CurieWeiss.exactPotential p.N (beta p) x))) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

private theorem actualGreenScaleMass_hasDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (actualGreenScaleMass p)
      ((p.N : ℝ)*(-CurieWeiss.exactDrift p.N (beta p) x /
        CurieWeiss.exactAmplitude p.N (beta p) x)*actualGreenScaleMass p x +
        (CurieWeiss.exactAmplitude p.N (beta p) x)⁻¹) x := by
  have hV := actual_potential_hasDerivAt_padding p a b ha hb hpos x hx
  have hM := actualGreenInnerMass_hasDerivAt p a b ha hb hpos x hx
  have hd := ((hV.const_mul (p.N : ℝ)).exp).mul hM
  convert hd using 1
  · rfl
  · rw [← actualGreen_scale_density_cancel p x]
    unfold actualGreenScaleMass
    ring

private theorem actualGreenValue_hasSecondDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (deriv (actualGreenValue p))
      ((p.N : ℝ)*(-CurieWeiss.exactDrift p.N (beta p) x /
        CurieWeiss.exactAmplitude p.N (beta p) x)*deriv (actualGreenValue p) x -
        (p.N : ℝ)/CurieWeiss.exactAmplitude p.N (beta p) x) x := by
  have hQ := actualGreenScaleMass_hasDerivAt p a b ha hb hpos x hx
  have hdu := (actualGreenValue_hasDerivAt p a b ha hb hpos x hx).deriv
  have hd : HasDerivAt (fun y : ℝ => -(p.N : ℝ)*actualGreenScaleMass p y)
      ((p.N : ℝ)*(-CurieWeiss.exactDrift p.N (beta p) x /
        CurieWeiss.exactAmplitude p.N (beta p) x)*deriv (actualGreenValue p) x -
        (p.N : ℝ)/CurieWeiss.exactAmplitude p.N (beta p) x) x := by
    convert hQ.const_mul (-(p.N : ℝ)) using 1
    rw [hdu]
    simp only [div_eq_mul_inv]
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (actualGreenValue_hasDerivAt p a b ha hb hpos y hy).deriv

private theorem actualGreenValue_backward_equation (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    CurieWeiss.exactDrift p.N (beta p) x * deriv (actualGreenValue p) x +
      (CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ)) *
        deriv (deriv (actualGreenValue p)) x = -1 := by
  rw [(actualGreenValue_hasSecondDerivAt p a b ha hb hpos x hx).deriv]
  have hN : (p.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.N_pos).ne'
  have hA : CurieWeiss.exactAmplitude p.N (beta p) x ≠ 0 :=
    (hpos x ⟨hx.1.le,hx.2.le⟩).ne'
  field_simp [hN,hA]
  <;> ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
