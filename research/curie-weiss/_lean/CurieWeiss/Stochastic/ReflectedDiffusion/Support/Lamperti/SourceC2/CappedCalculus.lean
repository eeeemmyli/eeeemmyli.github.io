module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.CappedInverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Genuine C2 of the capped auxiliary inverse ONLY in the open raw image.
This image will contain the entire closed physical image. No C2 is asserted
at the outer caps; no default projected derivative at -1 is used. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private def rawTargetInterior (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) : Set ℝ :=
  Ioo (rawClosedChart p a b ha hb hpos ⟨a,⟨le_rfl,by linarith⟩⟩)
    (rawClosedChart p a b ha hb hpos ⟨b,⟨by linarith,le_rfl⟩⟩)

private theorem cappedRawInverse_local_equation (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ rawTargetInterior p a b ha hb hpos) :
    (-1 + ∫ y in (-1 : ℝ)..cappedRawInverse p a b ha hb hpos z,
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))⁻¹) = z := by
  have hs := cappedRawInverse_characterization p a b ha hb hpos z
  have he := (hs.2 ⟨cappedRawInverse p a b ha hb hpos z,hs.1⟩).mpr rfl
  have hp : (rawTargetProjection p a b ha hb hpos z).val = z := by
    exact congrArg Subtype.val (projIcc_of_mem _ ⟨hz.1.le,hz.2.le⟩)
  exact he.trans hp

private theorem cappedRawInverse_hasDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ rawTargetInterior p a b ha hb hpos) :
    HasDerivAt (cappedRawInverse p a b ha hb hpos)
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
        (cappedRawInverse p a b ha hb hpos z)/(p.N : ℝ))) z := by
  have hx := (cappedRawInverse_characterization p a b ha hb hpos z).1
  have hp := hpos _ hx
  have hd := raw_primitive_hasDerivAt_closed p a b ha hb hpos _ hx
  have he : ∀ᶠ y in 𝓝 z,
      (-1 + ∫ x in (-1 : ℝ)..cappedRawInverse p a b ha hb hpos y,
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ)))⁻¹) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact cappedRawInverse_local_equation p a b ha hb hpos y hy
  have h := HasDerivAt.of_local_left_inverse (cappedRawInverse_continuous p a b ha hb hpos).continuousAt
    hd (inv_ne_zero hp.ne') he
  simpa only [inv_inv] using h

private theorem cappedRawInverse_contDiffOn_one (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    ContDiffOn ℝ 1 (cappedRawInverse p a b ha hb hpos) (rawTargetInterior p a b ha hb hpos) := by
  have hopen : IsOpen (rawTargetInterior p a b ha hb hpos) := isOpen_Ioo
  rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen hopen]
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact (cappedRawInverse_hasDerivAt p a b ha hb hpos z hz).differentiableAt.differentiableWithinAt
  · intro h; norm_num at h
  · rw [contDiffOn_zero]
    exact ((raw_noise_continuous p).comp (cappedRawInverse_continuous p a b ha hb hpos)).continuousOn.congr
      (fun z hz => (cappedRawInverse_hasDerivAt p a b ha hb hpos z hz).deriv)

private theorem cappedRawInverse_contDiffOn_two (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    ContDiffOn ℝ 2 (cappedRawInverse p a b ha hb hpos) (rawTargetInterior p a b ha hb hpos) := by
  have hopen : IsOpen (rawTargetInterior p a b ha hb hpos) := isOpen_Ioo
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen hopen]
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact (cappedRawInverse_hasDerivAt p a b ha hb hpos z hz).differentiableAt.differentiableWithinAt
  · intro h; norm_num at h
  · have hs : ContDiffOn ℝ 1 (fun x : ℝ => Real.sqrt
        (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))) (Icc a b) := by
      intro x hx
      exact (raw_noise_contDiffAt_of_pos p 1 x (hpos x hx)).contDiffWithinAt
    have hm : MapsTo (cappedRawInverse p a b ha hb hpos)
        (rawTargetInterior p a b ha hb hpos) (Icc a b) :=
      fun z _ => (cappedRawInverse_characterization p a b ha hb hpos z).1
    exact (hs.comp (cappedRawInverse_contDiffOn_one p a b ha hb hpos) hm).congr
      (fun z hz => (cappedRawInverse_hasDerivAt p a b ha hb hpos z hz).deriv)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
