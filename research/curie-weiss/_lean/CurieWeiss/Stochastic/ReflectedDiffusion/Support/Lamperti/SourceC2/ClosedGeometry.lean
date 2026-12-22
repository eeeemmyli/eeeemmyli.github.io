module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.RawPrimitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Closed positive-padding geometry. The auxiliary chart has the literal
raw primitive on its proof-restricted CLOSED carrier. Unique inverse points
are established before any inverse choice. Nothing is asserted off-domain. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem raw_reciprocal_intervalIntegrable_closed (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun y : ℝ => (Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) volume (-1) x := by
  have hsub : uIcc (-1 : ℝ) x ⊆ Icc a b := by
    intro y hy
    rcases le_total (-1 : ℝ) x with h | h
    · rw [uIcc_of_le h] at hy
      exact ⟨ha.le.trans hy.1,hy.2.trans hx.2⟩
    · rw [uIcc_of_ge h] at hy
      exact ⟨hx.1.trans hy.1,hy.2.trans (by linarith)⟩
  exact ((raw_reciprocal_contDiffOn p a b hpos 0).continuousOn.mono hsub).intervalIntegrable

private theorem raw_primitive_hasDerivAt_closed (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivAt (fun z : ℝ => -1 + ∫ y in (-1 : ℝ)..z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹)
      ((Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ)))⁻¹) x := by
  have hc := ((raw_noise_contDiffAt_of_pos p 1 x (hpos x hx)).inv (hpos x hx).ne').continuousAt
  have hm : Measurable (fun y : ℝ => (Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) :=
    (raw_noise_continuous p).measurable.inv
  exact (intervalIntegral.integral_hasDerivAt_right
    (raw_reciprocal_intervalIntegrable_closed p a b ha hb hpos x hx)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_add (-1)

private def rawClosedChart (p : Parameters) (a b : ℝ) (_ha : a < -1) (_hb : 0 < b)
    (_hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : Icc a b) : ℝ :=
  -1 + ∫ y in (-1 : ℝ)..x.val,
    (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹

private theorem raw_closed_primitive_strictMonoOn (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    StrictMonoOn (fun z : ℝ => -1 + ∫ y in (-1 : ℝ)..z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) (Icc a b) := by
  have hc : ContinuousOn (fun z : ℝ => -1 + ∫ y in (-1 : ℝ)..z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) (Icc a b) := by
    intro x hx
    exact (raw_primitive_hasDerivAt_closed p a b ha hb hpos x hx).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
  intro x hx
  rw [interior_Icc] at hx
  have hxc : x ∈ Icc a b := ⟨hx.1.le,hx.2.le⟩
  rw [(raw_primitive_hasDerivAt_closed p a b ha hb hpos x hxc).deriv]
  exact inv_pos.mpr (hpos x hxc)

private theorem rawClosedChart_strictMono (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    StrictMono (rawClosedChart p a b ha hb hpos) := by
  intro x y hxy
  exact raw_closed_primitive_strictMonoOn p a b ha hb hpos x.property y.property hxy

private theorem raw_closed_image_Icc (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    let F : ℝ → ℝ := fun z => -1 + ∫ y in (-1 : ℝ)..z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹
    F '' Icc a b = Icc (F a) (F b) := by
  dsimp only
  apply ContinuousOn.image_Icc_of_monotoneOn (by linarith : a ≤ b)
  · intro x hx
    exact (raw_primitive_hasDerivAt_closed p a b ha hb hpos x hx).continuousAt.continuousWithinAt
  · exact (raw_closed_primitive_strictMonoOn p a b ha hb hpos).monotoneOn

private theorem rawClosedChart_inverse_point_existsUnique (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    let hab : a ≤ b := by linarith
    ∀ z : Icc (rawClosedChart p a b ha hb hpos ⟨a,⟨le_rfl,hab⟩⟩)
      (rawClosedChart p a b ha hb hpos ⟨b,⟨hab,le_rfl⟩⟩),
      ∃! x : Icc a b, rawClosedChart p a b ha hb hpos x = z.val := by
  dsimp only
  intro z
  have hz : z.val ∈ (fun v : ℝ => -1 + ∫ y in (-1 : ℝ)..v,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) '' Icc a b := by
    rw [raw_closed_image_Icc p a b ha hb hpos]
    exact z.property
  obtain ⟨x,hx,heq⟩ := hz
  refine ⟨⟨x,hx⟩,heq,?_⟩
  intro y hy
  exact (rawClosedChart_strictMono p a b ha hb hpos).injective (hy.trans heq.symm)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
