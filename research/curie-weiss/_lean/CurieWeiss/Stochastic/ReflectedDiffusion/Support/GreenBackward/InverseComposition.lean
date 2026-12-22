module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.OuterPrimitive
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.SourceBridge

/-! Green composition uses the SAME raw-noise padding a,b as the inverse.
No unrelated padding is identified, and no smoothness at outer caps is claimed. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private theorem cappedRawInverse_mem_open_source (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ rawTargetInterior p a b ha hb hnoise) :
    cappedRawInverse p a b ha hb hnoise z ∈ Ioo a b := by
  have hg := (cappedRawInverse_characterization p a b ha hb hnoise z).1
  have he := cappedRawInverse_local_equation p a b ha hb hnoise z hz
  constructor
  · by_contra! hle
    have hga : cappedRawInverse p a b ha hb hnoise z = a := le_antisymm hle hg.1
    rw [hga] at he
    have heq : (-1 + ∫ y in (-1 : ℝ)..a,
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) =
      rawClosedChart p a b ha hb hnoise ⟨a,⟨le_rfl,by linarith⟩⟩ := rfl
    rw [heq] at he
    exact (ne_of_lt hz.1) he
  · by_contra! hge
    have hgb : cappedRawInverse p a b ha hb hnoise z = b := le_antisymm hg.2 hge
    rw [hgb] at he
    have heq : (-1 + ∫ y in (-1 : ℝ)..b,
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) =
      rawClosedChart p a b ha hb hnoise ⟨b,⟨by linarith,le_rfl⟩⟩ := rfl
    rw [heq] at he
    exact (ne_of_gt hz.2) he

private theorem actualGreenValue_inverse_contDiffOn_two (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    ContDiffOn ℝ 2 (fun z : ℝ => actualGreenValue p (cappedRawInverse p a b ha hb hnoise z))
      (rawTargetInterior p a b ha hb hnoise) := by
  have hAmp : ∀ y ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) y :=
    fun y hy => actual_amplitude_pos_of_raw_noise p y (hnoise y hy)
  exact (actualGreenValue_contDiffOn_two p a b ha hb hAmp).comp
    (cappedRawInverse_contDiffOn_two p a b ha hb hnoise)
    (fun z hz => cappedRawInverse_mem_open_source p a b ha hb hnoise z hz)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
