module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ProjectedCoefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact source-coefficient Lamperti primitive, with the source's literal
projection and physical time normalization. C1 is proved globally; no C2 claim
at the lower projection point, inverse, reflected solution or Ito formula. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem projected_noise_everywhere_positive (p : Parameters) (x : ℝ) :
    0 < Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)) := by
  obtain ⟨c,hc,hbound⟩ := actual_projected_noise_positive_lower p
  exact hc.trans_le (hbound x)

private theorem projected_inverse_noise_continuous (p : Parameters) :
    Continuous (fun x : ℝ => (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)))⁻¹) := by
  obtain ⟨C,hC⟩ := actual_projected_noise_lipschitz p
  have hi := hC.continuous.inv₀ (fun x => (projected_noise_everywhere_positive p x).ne')
  have he : ((fun x : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)))⁻¹) =
      (fun x : ℝ => (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)))⁻¹) := by funext x; rfl
  rwa [he] at hi

private def lampertiChart (p : Parameters) (x : ℝ) : ℝ :=
  -1 + ∫ y in (-1 : ℝ)..x,
    (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection y) / (p.N : ℝ)))⁻¹

private theorem lampertiChart_hasDerivAt (p : Parameters) (x : ℝ) :
    HasDerivAt (lampertiChart p)
      ((Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)))⁻¹) x := by
  have hc := projected_inverse_noise_continuous p
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-1) x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact hd.const_add (-1)

private theorem lampertiChart_contDiff_one (p : Parameters) : ContDiff ℝ 1 (lampertiChart p) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (lampertiChart_hasDerivAt p x).differentiableAt, ?_⟩
  have he : deriv (lampertiChart p) =
      (fun x : ℝ => (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection x) / (p.N : ℝ)))⁻¹) :=
    funext (fun x => (lampertiChart_hasDerivAt p x).deriv)
  rw [he]
  exact projected_inverse_noise_continuous p

private theorem lampertiChart_strictMono (p : Parameters) : StrictMono (lampertiChart p) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(lampertiChart_hasDerivAt p x).deriv]
  exact inv_pos.mpr (projected_noise_everywhere_positive p x)

private theorem lampertiChart_left (p : Parameters) : lampertiChart p (-1) = -1 := by
  simp [lampertiChart]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
