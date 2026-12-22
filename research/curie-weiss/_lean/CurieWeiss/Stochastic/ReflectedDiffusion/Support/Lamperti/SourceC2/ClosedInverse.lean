module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ClosedGeometry
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-! The unique CLOSED raw-chart inverse. Its carrier is the exact closed
image, so no off-image fallback exists. Continuity is proved by the compact
continuous bijection, not assumed as a source/model premise. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private abbrev RawTargetInterval (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :=
  Icc (rawClosedChart p a b ha hb hpos ⟨a,⟨le_rfl,by linarith⟩⟩)
    (rawClosedChart p a b ha hb hpos ⟨b,⟨by linarith,le_rfl⟩⟩)

private def rawClosedInverse (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : RawTargetInterval p a b ha hb hpos) : Icc a b :=
  Classical.choose (rawClosedChart_inverse_point_existsUnique p a b ha hb hpos z)

private theorem rawClosedInverse_characterization (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : RawTargetInterval p a b ha hb hpos) :
    rawClosedChart p a b ha hb hpos (rawClosedInverse p a b ha hb hpos z) = z.val ∧
    ∀ x : Icc a b, rawClosedChart p a b ha hb hpos x = z.val ↔ x = rawClosedInverse p a b ha hb hpos z := by
  have h := Classical.choose_spec (rawClosedChart_inverse_point_existsUnique p a b ha hb hpos z)
  refine ⟨h.1,fun x => ⟨fun hx => h.2 x hx,?_⟩⟩
  rintro rfl
  exact h.1

private theorem rawClosedChart_maps_target (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : Icc a b) : rawClosedChart p a b ha hb hpos x ∈ RawTargetInterval p a b ha hb hpos := by
  have hs := (rawClosedChart_strictMono p a b ha hb hpos).monotone
  exact ⟨hs (show (⟨a,⟨le_rfl,by linarith⟩⟩ : Icc a b) ≤ x from x.property.1),
    hs (show x ≤ (⟨b,⟨by linarith,le_rfl⟩⟩ : Icc a b) from x.property.2)⟩

private theorem rawClosedInverse_chart (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : Icc a b) :
    rawClosedInverse p a b ha hb hpos
      ⟨rawClosedChart p a b ha hb hpos x,rawClosedChart_maps_target p a b ha hb hpos x⟩ = x := by
  symm
  exact ((rawClosedInverse_characterization p a b ha hb hpos _).2 x).mp rfl

private theorem rawClosedInverse_continuous (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    Continuous (rawClosedInverse p a b ha hb hpos) := by
  let e : Icc a b ≃ RawTargetInterval p a b ha hb hpos :=
    { toFun := fun x => ⟨rawClosedChart p a b ha hb hpos x,
        rawClosedChart_maps_target p a b ha hb hpos x⟩
      invFun := rawClosedInverse p a b ha hb hpos
      left_inv := rawClosedInverse_chart p a b ha hb hpos
      right_inv := fun z => Subtype.ext (rawClosedInverse_characterization p a b ha hb hpos z).1 }
  have hc : Continuous e := by
    apply Continuous.subtype_mk
    have hf : ContinuousOn (fun z : ℝ => -1 + ∫ y in (-1 : ℝ)..z,
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) (Icc a b) := by
      intro x hx
      exact (raw_primitive_hasDerivAt_closed p a b ha hb hpos x hx).continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp hf
  exact hc.homeoOfEquivCompactToT2.continuous_invFun

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
