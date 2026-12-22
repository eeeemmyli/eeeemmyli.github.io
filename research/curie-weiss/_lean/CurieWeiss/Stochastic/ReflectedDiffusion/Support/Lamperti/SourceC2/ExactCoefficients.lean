module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.SourceBridge
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.TransformedDrift

/-! Exact original finite-N drift, variance and reflecting-regulator factors.
These are analytic coefficients for the future actual Ito identification,
not a stochastic process or MFPT representation theorem. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem source_inverse_physical_range (p : Parameters) (z : ℝ)
    (hz : z ∈ Icc (-1 : ℝ) (lampertiChart p 0)) : inverseChart p z ∈ Icc (-1 : ℝ) 0 := by
  constructor
  · have h := (inverseChart_strictMono p).monotone hz.1
    simpa only [inverseChart_left] using h
  · have h := (inverseChart_strictMono p).monotone hz.2
    simpa only [inverseChart_chart] using h

private theorem source_C2_drift_match (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) (lampertiChart p 0)) :
    deriv (cappedRawInverse p a b ha hb hpos) z * transformedDrift p z +
      deriv (deriv (cappedRawInverse p a b ha hb hpos)) z / 2 =
      CurieWeiss.exactDrift p.N (beta p) (inverseChart p z) := by
  have hdom := physical_image_inside_raw_open_image p a b ha hb hpos hz
  have hd := (cappedRawInverse_hasDerivAt p a b ha hb hpos z hdom).deriv
  have hdd := (cappedRawInverse_has_second_derivative p a b ha hb hpos z hdom).deriv
  have he := cappedRawInverse_source_agreement p a b ha hb hpos z hz
  have hx := source_inverse_physical_range p z hz
  have hf := transformedDrift_source_identity p (inverseChart p z) hx
  rw [chart_inverseChart] at hf
  rw [hd,hdd,he,hf]
  let σ : ℝ := Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p z)/(p.N : ℝ))
  let d : ℝ := deriv (fun x : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))) (inverseChart p z)
  let B : ℝ := CurieWeiss.exactDrift p.N (beta p) (inverseChart p z)
  change σ*(B/σ-d/2)+d*σ/2=B
  calc
    _ = (σ*B)/σ := by ring
    _ = B := mul_div_cancel_left₀ B (actual_noise_pos p _ hx).ne'

private theorem source_C2_variance_match (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ)))
    (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) (lampertiChart p 0)) :
    (deriv (cappedRawInverse p a b ha hb hpos) z)^2 =
      2*CurieWeiss.exactAmplitude p.N (beta p) (inverseChart p z)/(p.N : ℝ) := by
  have hdom := physical_image_inside_raw_open_image p a b ha hb hpos hz
  rw [(cappedRawInverse_hasDerivAt p a b ha hb hpos z hdom).deriv,
    cappedRawInverse_source_agreement p a b ha hb hpos z hz]
  exact Real.sq_sqrt (Real.sqrt_pos.mp (actual_noise_pos p _ (source_inverse_physical_range p z hz))).le

private theorem source_C2_regulator_factor (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ y ∈ Icc a b, 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) :
    deriv (cappedRawInverse p a b ha hb hpos) (-1) =
      Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N : ℝ)) := by
  have hbound : -1 ≤ lampertiChart p 0 := by
    have h := (lampertiChart_strictMono p).monotone (show (-1 : ℝ) ≤ 0 by norm_num)
    rwa [lampertiChart_left] at h
  have hz : (-1 : ℝ) ∈ Icc (-1 : ℝ) (lampertiChart p 0) := ⟨le_rfl,hbound⟩
  have hd := (cappedRawInverse_hasDerivAt p a b ha hb hpos (-1)
    (physical_image_inside_raw_open_image p a b ha hb hpos hz)).deriv
  have he := cappedRawInverse_source_agreement p a b ha hb hpos (-1) hz
  rw [inverseChart_left] at he
  simpa only [he] using hd

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
