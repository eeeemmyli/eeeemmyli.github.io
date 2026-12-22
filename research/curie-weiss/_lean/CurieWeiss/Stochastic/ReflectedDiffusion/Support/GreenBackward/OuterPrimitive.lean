module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.InnerMass

/-! Literal source Green function with the EXACT external N factor.
Ambient C2 is proved only on a genuine unprojected open padding. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private def actualGreenScaleMass (p : Parameters) (x : ℝ) : ℝ :=
  Real.exp ((p.N : ℝ)*CurieWeiss.exactPotential p.N (beta p) x) * actualGreenInnerMass p x

private def actualGreenValue (p : Parameters) (v : ℝ) : ℝ :=
  (p.N : ℝ) * ∫ y in v..0, actualGreenScaleMass p y

private theorem actualGreenScaleMass_contDiffOn_one (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContDiffOn ℝ 1 (actualGreenScaleMass p) (Ioo a b) := by
  have hV : ContDiffOn ℝ 1 (CurieWeiss.exactPotential p.N (beta p)) (Ioo a b) :=
    (actual_potential_contDiffOn_two_padding p a b ha hb hpos).of_le (by norm_num)
  have hM : ContDiffOn ℝ 1 (actualGreenInnerMass p) (Ioo a b) :=
    (actualGreenInnerMass_contDiffOn_two p a b ha hb hpos).of_le (by norm_num)
  exact (contDiffOn_const.mul hV).exp.mul hM

private theorem actualGreenScaleMass_intervalIntegrable (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    IntervalIntegrable (actualGreenScaleMass p) volume x 0 := by
  have hzero : (0 : ℝ) ∈ Ioo a b := ⟨by linarith,hb⟩
  have hsub : uIcc x (0 : ℝ) ⊆ Ioo a b := by
    intro y hy
    rcases le_total x (0 : ℝ) with h | h
    · rw [uIcc_of_le h] at hy
      exact ⟨hx.1.trans_le hy.1,hy.2.trans_lt hzero.2⟩
    · rw [uIcc_of_ge h] at hy
      exact ⟨hzero.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
  exact ((actualGreenScaleMass_contDiffOn_one p a b ha hb hpos).continuousOn.mono hsub).intervalIntegrable

private theorem actualGreenValue_hasDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (actualGreenValue p) (-(p.N : ℝ)*actualGreenScaleMass p x) x := by
  have hc := (actualGreenScaleMass_contDiffOn_one p a b ha hb hpos).continuousOn
  have hd := (intervalIntegral.integral_hasDerivAt_left
    (actualGreenScaleMass_intervalIntegrable p a b ha hb hpos x hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))).const_mul (p.N : ℝ)
  convert hd using 1 <;> first | rfl | ring

private theorem actualGreenValue_contDiffOn_two (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContDiffOn ℝ 2 (actualGreenValue p) (Ioo a b) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (actualGreenValue_hasDerivAt p a b ha hb hpos x hx).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · exact (contDiffOn_const.mul
      (actualGreenScaleMass_contDiffOn_one p a b ha hb hpos)).congr
      (fun x hx => (actualGreenValue_hasDerivAt p a b ha hb hpos x hx).deriv)

private theorem actualGreenValue_dirichlet (p : Parameters) : actualGreenValue p 0 = 0 := by
  simp only [actualGreenValue,intervalIntegral.integral_same,mul_zero]

private theorem actualGreenValue_neumann (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    deriv (actualGreenValue p) (-1) = 0 := by
  rw [(actualGreenValue_hasDerivAt p a b ha hb hpos (-1) ⟨ha,by linarith⟩).deriv]
  simp only [actualGreenScaleMass,actualGreenInnerMass_left,mul_zero]

private theorem actualGreenValue_nonneg_physical (p : Parameters) (v : ℝ)
    (hv : v ∈ Icc (-1 : ℝ) 0) : 0 ≤ actualGreenValue p v := by
  apply mul_nonneg (Nat.cast_nonneg p.N)
  apply intervalIntegral.integral_nonneg hv.2
  intro y hy
  exact mul_nonneg (Real.exp_pos _).le
    (actualGreenInnerMass_nonneg_physical p y ⟨hv.1.trans hy.1,hy.2⟩)

private theorem actualGreenValue_eq_literal_GD (p : Parameters) (i : Initial p) :
    actualGreenValue p (position p i.val) = GD p i := rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
