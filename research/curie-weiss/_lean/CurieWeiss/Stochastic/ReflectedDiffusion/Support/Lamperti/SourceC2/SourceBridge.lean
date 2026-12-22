module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.CappedCalculus
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.PhysicalNeighbourhood

/-! Complete source-compatible inverse test-function bridge. The whole closed
physical image, including reflecting and absorbing endpoints, is in a proved
open C2 domain. Derivatives use the AMBIENT UNPROJECTED finite-N sigma.
No source SDE or stochastic expectation is asserted by this analytic result. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem cappedRawInverse_has_second_derivative (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ rawTargetInterior p a b ha hb hpos) :
    HasDerivAt (deriv (cappedRawInverse p a b ha hb hpos))
      ((deriv (fun x : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))))
        (cappedRawInverse p a b ha hb hpos z) *
        Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (cappedRawInverse p a b ha hb hpos z)/(p.N : ℝ))) z := by
  have hx := (cappedRawInverse_characterization p a b ha hb hpos z).1
  have hnoise := (raw_noise_contDiffAt_of_pos p 1 _ (hpos _ hx)).differentiableAt one_ne_zero
  have hcomp := hnoise.hasDerivAt.comp z (cappedRawInverse_hasDerivAt p a b ha hb hpos z hz)
  have he : deriv (cappedRawInverse p a b ha hb hpos) =ᶠ[𝓝 z]
      (fun y : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
        (cappedRawInverse p a b ha hb hpos y)/(p.N : ℝ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact (cappedRawInverse_hasDerivAt p a b ha hb hpos y hy).deriv
  exact hcomp.congr_of_eventuallyEq he

private theorem actual_source_C2_inverse_bridge (p : Parameters) :
    ∃ (a b : ℝ) (ha : a < -1) (hb : 0 < b)
      (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))),
      Icc (-1 : ℝ) (lampertiChart p 0) ⊆ rawTargetInterior p a b ha hb hpos ∧
      ContDiffOn ℝ 2 (cappedRawInverse p a b ha hb hpos) (rawTargetInterior p a b ha hb hpos) ∧
      ∀ z ∈ Icc (-1 : ℝ) (lampertiChart p 0),
        cappedRawInverse p a b ha hb hpos z = inverseChart p z ∧
        HasDerivAt (cappedRawInverse p a b ha hb hpos)
          (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p z)/(p.N : ℝ))) z ∧
        HasDerivAt (deriv (cappedRawInverse p a b ha hb hpos))
          ((deriv (fun x : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))))
            (inverseChart p z) *
            Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p z)/(p.N : ℝ))) z := by
  obtain ⟨a,b,ha,hb,hpos⟩ := raw_noise_positive_padding p
  have hdom : Icc (-1 : ℝ) (lampertiChart p 0) ⊆ rawTargetInterior p a b ha hb hpos :=
    physical_image_inside_raw_open_image p a b ha hb hpos
  refine ⟨a,b,ha,hb,hpos,hdom,cappedRawInverse_contDiffOn_two p a b ha hb hpos,?_⟩
  intro z hz
  have he := cappedRawInverse_source_agreement p a b ha hb hpos z hz
  refine ⟨he,?_,?_⟩
  · simpa only [he] using cappedRawInverse_hasDerivAt p a b ha hb hpos z (hdom hz)
  · simpa only [he] using cappedRawInverse_has_second_derivative p a b ha hb hpos z (hdom hz)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
