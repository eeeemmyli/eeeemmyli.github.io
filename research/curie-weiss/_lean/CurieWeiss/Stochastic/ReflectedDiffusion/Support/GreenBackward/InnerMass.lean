module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.PotentialPadding

/-! Literal finite-N inner Green mass. This is the inner mass BEFORE
the essential external factor N in the source Green function. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private def actualGreenDensity (p : Parameters) (x : ℝ) : ℝ :=
  (CurieWeiss.exactAmplitude p.N (beta p) x)⁻¹ *
    Real.exp (-((p.N : ℝ)*CurieWeiss.exactPotential p.N (beta p) x))

private def actualGreenInnerMass (p : Parameters) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..x, actualGreenDensity p y

private theorem actualGreenDensity_contDiffOn_one (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContDiffOn ℝ 1 (actualGreenDensity p) (Ioo a b) := by
  have hV : ContDiffOn ℝ 1 (CurieWeiss.exactPotential p.N (beta p)) (Ioo a b) :=
    (actual_potential_contDiffOn_two_padding p a b ha hb hpos).of_le (by norm_num)
  have hA : ContDiffOn ℝ 1 (CurieWeiss.exactAmplitude p.N (beta p)) (Ioo a b) :=
    (actual_amplitude_contDiff p 1).contDiffOn
  exact (hA.inv (fun x hx => (hpos x ⟨hx.1.le,hx.2.le⟩).ne')).mul
    ((contDiffOn_const.mul hV).neg.exp)

private theorem actualGreenDensity_intervalIntegrable (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    IntervalIntegrable (actualGreenDensity p) volume (-1) x := by
  have hsub : uIcc (-1 : ℝ) x ⊆ Ioo a b := by
    intro y hy
    rcases le_total (-1 : ℝ) x with h | h
    · rw [uIcc_of_le h] at hy
      exact ⟨ha.trans_le hy.1,hy.2.trans_lt hx.2⟩
    · rw [uIcc_of_ge h] at hy
      exact ⟨hx.1.trans_le hy.1,hy.2.trans_lt (by linarith)⟩
  exact ((actualGreenDensity_contDiffOn_one p a b ha hb hpos).continuousOn.mono hsub).intervalIntegrable

private theorem actualGreenInnerMass_hasDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (actualGreenInnerMass p) (actualGreenDensity p x) x := by
  have hc := (actualGreenDensity_contDiffOn_one p a b ha hb hpos).continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    (actualGreenDensity_intervalIntegrable p a b ha hb hpos x hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

private theorem actualGreenInnerMass_contDiffOn_two (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContDiffOn ℝ 2 (actualGreenInnerMass p) (Ioo a b) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (actualGreenInnerMass_hasDerivAt p a b ha hb hpos x hx).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · exact (actualGreenDensity_contDiffOn_one p a b ha hb hpos).congr
      (fun x hx => (actualGreenInnerMass_hasDerivAt p a b ha hb hpos x hx).deriv)

private theorem actualGreenInnerMass_left (p : Parameters) : actualGreenInnerMass p (-1) = 0 := by
  simp only [actualGreenInnerMass,intervalIntegral.integral_same]

private theorem actualGreenDensity_pos_physical (p : Parameters) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 0) : 0 < actualGreenDensity p x := by
  exact mul_pos (inv_pos.mpr
    (CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hx.1 (by linarith [hx.2])))
    (Real.exp_pos _)

private theorem actualGreenInnerMass_nonneg_physical (p : Parameters) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 0) : 0 ≤ actualGreenInnerMass p x := by
  apply intervalIntegral.integral_nonneg hx.1
  intro y hy
  exact (actualGreenDensity_pos_physical p y ⟨hy.1,hy.2.trans hx.2⟩).le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
