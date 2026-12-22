module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ClosedInverse
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.InverseChart

/-! A genuine globally specified CAPPED auxiliary inverse, not an inverse
outside its raw image. The inverse equation is stated with the explicit
clamped target. On the physical image it equals the source inverse exactly.
C2 at the outer caps is NOT asserted. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem raw_target_order (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    rawClosedChart p a b ha hb hpos ⟨a,⟨le_rfl,by linarith⟩⟩ ≤
      rawClosedChart p a b ha hb hpos ⟨b,⟨by linarith,le_rfl⟩⟩ :=
  (rawClosedChart_strictMono p a b ha hb hpos).monotone (by change a ≤ b; linarith)

private def rawTargetProjection (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) : RawTargetInterval p a b ha hb hpos :=
  projIcc _ _ (raw_target_order p a b ha hb hpos) z

private def cappedRawInverse (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) : ℝ :=
  (rawClosedInverse p a b ha hb hpos (rawTargetProjection p a b ha hb hpos z)).val

private theorem cappedRawInverse_characterization (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) :
    cappedRawInverse p a b ha hb hpos z ∈ Icc a b ∧
    ∀ x : Icc a b, rawClosedChart p a b ha hb hpos x =
      (rawTargetProjection p a b ha hb hpos z).val ↔ x.val = cappedRawInverse p a b ha hb hpos z := by
  have hs := rawClosedInverse_characterization p a b ha hb hpos
    (rawTargetProjection p a b ha hb hpos z)
  refine ⟨(rawClosedInverse p a b ha hb hpos (rawTargetProjection p a b ha hb hpos z)).property,?_⟩
  intro x
  rw [hs.2 x]
  change (x = rawClosedInverse p a b ha hb hpos (rawTargetProjection p a b ha hb hpos z)) ↔
    x.val = (rawClosedInverse p a b ha hb hpos (rawTargetProjection p a b ha hb hpos z)).val
  constructor
  · intro h; exact congrArg Subtype.val h
  · exact Subtype.ext

private theorem cappedRawInverse_continuous (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    Continuous (cappedRawInverse p a b ha hb hpos) := by
  exact continuous_subtype_val.comp
    ((rawClosedInverse_continuous p a b ha hb hpos).comp (continuous_projIcc (h := raw_target_order p a b ha hb hpos)))

private theorem rawClosedChart_physical_agreement (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    rawClosedChart p a b ha hb hpos ⟨x,⟨ha.le.trans hx.1,hx.2.trans hb.le⟩⟩ = lampertiChart p x :=
  rawSourceChart_physical_agreement p a b ha hb hpos x hx

private theorem cappedRawInverse_chart_physical (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    cappedRawInverse p a b ha hb hpos (lampertiChart p x) = x := by
  let q : Icc a b := ⟨x,⟨ha.le.trans hx.1,hx.2.trans hb.le⟩⟩
  have hv : rawClosedChart p a b ha hb hpos q = lampertiChart p x :=
    rawClosedChart_physical_agreement p a b ha hb hpos x hx
  have hz : lampertiChart p x ∈ RawTargetInterval p a b ha hb hpos := by
    rw [← hv]
    exact rawClosedChart_maps_target p a b ha hb hpos q
  have hp : (rawTargetProjection p a b ha hb hpos (lampertiChart p x)).val = lampertiChart p x := by
    exact congrArg Subtype.val (projIcc_of_mem _ hz)
  have hf : rawClosedChart p a b ha hb hpos q =
      (rawTargetProjection p a b ha hb hpos (lampertiChart p x)).val := hv.trans hp.symm
  exact (((cappedRawInverse_characterization p a b ha hb hpos (lampertiChart p x)).2 q).mp hf).symm

private theorem cappedRawInverse_source_agreement (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) (lampertiChart p 0)) :
    cappedRawInverse p a b ha hb hpos z = inverseChart p z := by
  have h0 : -1 ≤ inverseChart p z := by
    have h := (inverseChart_strictMono p).monotone hz.1
    simpa only [inverseChart_left] using h
  have h1 : inverseChart p z ≤ 0 := by
    have h := (inverseChart_strictMono p).monotone hz.2
    simpa only [inverseChart_chart] using h
  have h := cappedRawInverse_chart_physical p a b ha hb hpos (inverseChart p z) ⟨h0,h1⟩
  rwa [chart_inverseChart] at h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
