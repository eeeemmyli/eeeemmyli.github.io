module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.Padding
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ChartPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Source-compatible raw chart on a proof-restricted positive neighborhood.
C2 is asserted ONLY on the open positive domain; no false global smoothness
of the projected chart at the reflecting boundary is used. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem raw_reciprocal_contDiffOn (p : Parameters) (a b : ℝ)
    (hpos : ∀ y ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun y : ℝ => (Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) (Icc a b) := by
  intro y hy
  exact ((raw_noise_contDiffAt_of_pos p n y (hpos y hy)).inv (hpos y hy).ne').contDiffWithinAt

private theorem raw_reciprocal_intervalIntegrable (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Ioo a b) :
    IntervalIntegrable (fun y : ℝ => (Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) volume (-1) x := by
  have hsub : uIcc (-1 : ℝ) x ⊆ Icc a b := by
    intro y hy
    rcases le_total (-1 : ℝ) x with h | h
    · rw [uIcc_of_le h] at hy
      exact ⟨ha.le.trans hy.1, hy.2.trans hx.2.le⟩
    · rw [uIcc_of_ge h] at hy
      exact ⟨hx.1.le.trans hy.1, hy.2.trans (by linarith)⟩
  exact ((raw_reciprocal_contDiffOn p a b hpos 0).continuousOn.mono hsub).intervalIntegrable

private def rawSourceChart (p : Parameters) (a b : ℝ) (_ha : a < -1) (_hb : 0 < b)
    (_hpos : ∀ y ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : Ioo a b) : ℝ :=
  -1 + ∫ y in (-1 : ℝ)..x.val,
    (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹

private theorem raw_primitive_hasDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun z : ℝ => -1 + ∫ y in (-1 : ℝ)..z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹)
      ((Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ)))⁻¹) x := by
  have hc := ((raw_noise_contDiffAt_of_pos p 1 x (hpos x ⟨hx.1.le,hx.2.le⟩)).inv
    (hpos x ⟨hx.1.le,hx.2.le⟩).ne').continuousAt
  have hm : Measurable (fun y : ℝ => (Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) :=
    (raw_noise_continuous p).measurable.inv
  exact (intervalIntegral.integral_hasDerivAt_right
    (raw_reciprocal_intervalIntegrable p a b ha hb hpos x hx)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_add (-1)

private theorem raw_primitive_contDiffOn_two (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    ContDiffOn ℝ 2 (fun z : ℝ => -1 + ∫ y in (-1 : ℝ)..z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) (Ioo a b) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (raw_primitive_hasDerivAt p a b ha hb hpos x hx).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · exact ((raw_reciprocal_contDiffOn p a b hpos 1).mono Ioo_subset_Icc_self).congr
      (fun x hx => (raw_primitive_hasDerivAt p a b ha hb hpos x hx).deriv)

private theorem rawSourceChart_physical_agreement (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    rawSourceChart p a b ha hb hpos ⟨x,⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩⟩ = lampertiChart p x := by
  unfold rawSourceChart lampertiChart
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  have hy' : y ∈ Icc (-1 : ℝ) x := by
    simpa only [uIcc_of_le hx.1] using hy
  change (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹ =
    (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection y)/(p.N : ℝ)))⁻¹
  rw [sourceProjection_of_mem y ⟨hy'.1,hy'.2.trans hx.2⟩]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
