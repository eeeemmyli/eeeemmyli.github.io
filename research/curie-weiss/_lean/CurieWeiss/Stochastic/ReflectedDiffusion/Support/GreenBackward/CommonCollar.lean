module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.InverseComposition
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.ClosedContinuity

/-! A PRODUCED joint actual-source collar for inverse and Green tests.
All witnesses use the SAME original positive-noise padding. The collar is
fixed-parameter only; no uniform near-critical radius is asserted. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private theorem actual_source_joint_test_collar (p : Parameters) :
    ∃ (a b : ℝ) (ha : a < -1) (hb : 0 < b)
      (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
      (ρ : ℝ),0<ρ ∧
      Icc (-1-ρ) (lampertiChart p 0+ρ)⊆rawTargetInterior p a b ha hb hnoise ∧
      (∀ z∈Icc (-1-ρ) (lampertiChart p 0+ρ),
        ContDiffAt ℝ 2 (cappedRawInverse p a b ha hb hnoise) z) ∧
      (∀ z∈Icc (-1-ρ) (lampertiChart p 0+ρ),
        ContDiffAt ℝ 2 (fun z => actualGreenValue p (cappedRawInverse p a b ha hb hnoise z)) z) ∧
      Continuous (fun z => actualGreenValue p (cappedRawInverse p a b ha hb hnoise z)) ∧
      ∀ z∈Icc (-1:ℝ) (lampertiChart p 0),cappedRawInverse p a b ha hb hnoise z=inverseChart p z := by
  obtain ⟨a,b,ha,hb,hnoise,hdom,hg,hsource⟩ := actual_source_C2_inverse_bridge p
  let l : ℝ := rawClosedChart p a b ha hb hnoise ⟨a,⟨le_rfl,by linarith⟩⟩
  let r : ℝ := rawClosedChart p a b ha hb hnoise ⟨b,⟨by linarith,le_rfl⟩⟩
  have hends : l < -1 ∧ lampertiChart p 0<r :=
    raw_endpoints_straddle_physical_image p a b ha hb hnoise
  let ρ : ℝ := min (-1-l) (r-lampertiChart p 0)/2
  have hρ : 0<ρ := by dsimp [ρ];exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hleft : ρ≤(-1-l)/2 := by
    dsimp [ρ]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hright : ρ≤(r-lampertiChart p 0)/2 := by
    dsimp [ρ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hcollar : Icc (-1-ρ) (lampertiChart p 0+ρ)⊆rawTargetInterior p a b ha hb hnoise := by
    intro z hz
    change l<z ∧ z<r
    constructor <;> linarith [hz.1,hz.2,hends.1,hends.2]
  refine ⟨a,b,ha,hb,hnoise,ρ,hρ,hcollar,?_,?_,actualGreenValue_inverse_continuous p a b ha hb hnoise,?_⟩
  · intro z hz
    exact hg.contDiffAt (isOpen_Ioo.mem_nhds (hcollar hz))
  · intro z hz
    exact (actualGreenValue_inverse_contDiffOn_two p a b ha hb hnoise).contDiffAt
      (isOpen_Ioo.mem_nhds (hcollar hz))
  · intro z hz
    exact (hsource z hz).1

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
