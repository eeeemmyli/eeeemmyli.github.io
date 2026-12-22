module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.CappedInverse

/-! The entire CLOSED physical transformed range lies STRICTLY inside the
open raw image. Thus future local C2 statements really cover both physical
endpoints, including the reflecting point -1. No parameter-uniform padding
or global C2 claim at the outer caps is made. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem raw_endpoints_straddle_physical_image (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    rawClosedChart p a b ha hb hpos ⟨a,⟨le_rfl,by linarith⟩⟩ < -1 ∧
    lampertiChart p 0 < rawClosedChart p a b ha hb hpos ⟨b,⟨by linarith,le_rfl⟩⟩ := by
  have hs := rawClosedChart_strictMono p a b ha hb hpos
  constructor
  · have h := hs (show (⟨a,⟨le_rfl,by linarith⟩⟩ : Icc a b) <
        ⟨-1,⟨ha.le,by linarith⟩⟩ from ha)
    have hm : rawClosedChart p a b ha hb hpos ⟨-1,⟨ha.le,by linarith⟩⟩ = -1 := by
      simp [rawClosedChart]
    exact h.trans_eq hm
  · have h := hs (show (⟨0,⟨by linarith,hb.le⟩⟩ : Icc a b) <
        ⟨b,⟨by linarith,le_rfl⟩⟩ from hb)
    have hm := rawClosedChart_physical_agreement p a b ha hb hpos 0 (by norm_num)
    exact hm.symm.trans_lt h

private theorem physical_image_inside_raw_open_image (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    Icc (-1 : ℝ) (lampertiChart p 0) ⊆
      Ioo (rawClosedChart p a b ha hb hpos ⟨a,⟨le_rfl,by linarith⟩⟩)
        (rawClosedChart p a b ha hb hpos ⟨b,⟨by linarith,le_rfl⟩⟩) := by
  intro z hz
  have h := raw_endpoints_straddle_physical_image p a b ha hb hpos
  exact ⟨h.1.trans_le hz.1,hz.2.trans_lt h.2⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
