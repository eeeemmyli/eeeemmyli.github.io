module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.SourceBridge
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceGeometry

/-! Actual finite-N matching value and first TWO derivative jets at the
upper physical join, using the SAME source raw-noise padding. This is jet
data only, not a claim that the splice is already proved C2. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem cappedRawInverse_upper_jets (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ))) :
    cappedRawInverse p a b ha hb hnoise (lampertiChart p 0)=0 ∧
    HasDerivAt (cappedRawInverse p a b ha hb hnoise)
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))) (lampertiChart p 0) ∧
    HasDerivAt (deriv (cappedRawInverse p a b ha hb hnoise)) 0 (lampertiChart p 0) := by
  have hc : lampertiChart p 0∈Icc (-1:ℝ) (lampertiChart p 0) :=
    ⟨(paper_transformed_target_above_lower p).le,le_rfl⟩
  have hJ := physical_image_inside_raw_open_image p a b ha hb hnoise hc
  have h0 : cappedRawInverse p a b ha hb hnoise (lampertiChart p 0)=0 := by
    rw [cappedRawInverse_source_agreement p a b ha hb hnoise _ hc,inverseChart_chart]
  refine ⟨h0,?_,?_⟩
  · have H := cappedRawInverse_hasDerivAt p a b ha hb hnoise _ hJ
    rwa [h0] at H
  · have H := cappedRawInverse_has_second_derivative p a b ha hb hnoise _ hJ
    rw [h0,(actual_noise_hasDerivAt_zero p).deriv,zero_mul] at H
    exact H

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
