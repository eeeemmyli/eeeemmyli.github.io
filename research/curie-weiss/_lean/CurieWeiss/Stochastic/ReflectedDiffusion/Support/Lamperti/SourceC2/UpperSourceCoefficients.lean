module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.UpperSourceDerivatives
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericProjectedCoefficients

/-! Whole reflected-half-line source identities for the actual mixed inverse.
At the upper join the derivative jets come from the proved gluing theorem;
above it the source projection and actual drift vanish exactly as prescribed. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem upperSourceInverse_agrees (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : -1≤z) : upperSourceInverse p a b ha hb hnoise z=inverseChart p z := by
  by_cases hzc : z≤lampertiChart p 0
  · simp only [upperSourceInverse,upperAffineSplice,if_pos hzc]
    exact cappedRawInverse_source_agreement p a b ha hb hnoise z ⟨hz,hzc⟩
  · simp only [upperSourceInverse,upperAffineSplice,if_neg hzc,zero_add]
    exact (inverseChart_upper_affine p z (lt_of_not_ge hzc).le).symm

private theorem upperSourceInverse_noise_match (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : -1≤z) :
    deriv (upperSourceInverse p a b ha hb hnoise) z=extendedSigma p (inverseChart p z) := by
  have hd := (upperSourceInverse_derivative_pieces p a b ha hb hnoise z hz).1.deriv
  rw [hd]
  unfold extendedSigma
  rw [generic_projection_eq_sourceProjection]
  by_cases hzc : z≤lampertiChart p 0
  · rw [if_pos hzc]
    have hdom := physical_image_inside_raw_open_image p a b ha hb hnoise ⟨hz,hzc⟩
    rw [(cappedRawInverse_hasDerivAt p a b ha hb hnoise z hdom).deriv,
      cappedRawInverse_source_agreement p a b ha hb hnoise z ⟨hz,hzc⟩,
      sourceProjection_of_mem _ (source_inverse_physical_range p z ⟨hz,hzc⟩)]
  · rw [if_neg hzc]
    have hx : 0 ≤ inverseChart p z := by
      have H := (inverseChart_strictMono p).monotone (lt_of_not_ge hzc).le
      simpa only [inverseChart_chart] using H
    rw [sourceProjection_of_right_le _ hx]

private theorem upperSourceInverse_variance_match (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : -1≤z) :
    (deriv (upperSourceInverse p a b ha hb hnoise) z)^2=
      2*CurieWeiss.exactAmplitude p.N (beta p) (physicalProjection (inverseChart p z))/(p.N:ℝ) := by
  rw [upperSourceInverse_noise_match p a b ha hb hnoise z hz]
  unfold extendedSigma
  apply Real.sq_sqrt
  rw [generic_projection_eq_sourceProjection]
  exact (Real.sqrt_pos.mp (projected_noise_everywhere_positive p (inverseChart p z))).le

private theorem upperSourceInverse_drift_match (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : -1≤z) :
    deriv (upperSourceInverse p a b ha hb hnoise) z*transformedDrift p z+
      deriv (deriv (upperSourceInverse p a b ha hb hnoise)) z/2=
        extendedDrift p (inverseChart p z) := by
  obtain ⟨hd,hdd⟩ := upperSourceInverse_derivative_pieces p a b ha hb hnoise z hz
  rw [hd.deriv,hdd.deriv]
  unfold extendedDrift
  rw [generic_projection_eq_sourceProjection]
  by_cases hzc : z≤lampertiChart p 0
  · rw [if_pos hzc,if_pos hzc,sourceProjection_of_mem _ (source_inverse_physical_range p z ⟨hz,hzc⟩)]
    exact source_C2_drift_match p a b ha hb hnoise z ⟨hz,hzc⟩
  · rw [if_neg hzc,if_neg hzc,transformedDrift_above_upper p z (lt_of_not_ge hzc).le]
    have hx : 0 ≤ inverseChart p z := by
      have H := (inverseChart_strictMono p).monotone (lt_of_not_ge hzc).le
      simpa only [inverseChart_chart] using H
    rw [actual_projected_drift_above_zero p _ hx]
    ring

private theorem upperSourceInverse_regulator_factor (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ))) :
    deriv (upperSourceInverse p a b ha hb hnoise) (-1)=
      Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ)) := by
  have hdc := (upperSourceInverse_derivative_pieces p a b ha hb hnoise (-1) le_rfl).1.deriv
  rw [hdc,if_pos (paper_transformed_target_above_lower p).le]
  exact source_C2_regulator_factor p a b ha hb hnoise

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
