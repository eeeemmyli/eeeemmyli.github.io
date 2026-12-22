module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedCausality
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.LocalReflectedExistence

/-! Arbitrary physical initial state and arbitrary Brownian-space adaptation.
These helpers do not assume an entire source solution, canonical law equality,
isometry or the desired stochastic equation. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private theorem generic_source_initial_chart_bounds (p : Parameters) (v : SourceInitial) :
    -1≤lampertiChart p v.val ∧ lampertiChart p v.val≤lampertiChart p 0 := by
  have hlo := (lampertiChart_strictMono p).monotone v.property.1
  rw [lampertiChart_left] at hlo
  exact ⟨hlo,(lampertiChart_strictMono p).monotone v.property.2⟩

private theorem generic_physical_projection_agrees (x : ℝ) (hx : x∈Icc (-1:ℝ) 0) :
    physicalProjection x=x := by
  simp only [physicalProjection,min_eq_right hx.2,max_eq_right hx.1]

private theorem generic_source_coefficients_agree (p : Parameters) (x : ℝ)
    (hx : x∈Icc (-1:ℝ) 0) :
    extendedDrift p x=CurieWeiss.exactDrift p.N (beta p) x ∧
    extendedSigma p x=Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N:ℝ)) := by
  simp only [extendedDrift,extendedSigma,generic_physical_projection_agrees x hx,and_self]

private theorem generic_brownian_path_measurable_past
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (t : ℝ≥0) :
    Measurable[F t,actualBrownianNatural t] W := by
  rw [actualBrownianNatural,Filtration.natural_eq_comap]
  apply measurable_comap_iff.mpr
  change Measurable[F t] (fun ω : Ω => fun s : Iic t => W ω s.val)
  have hcoord (s : Iic t) : Measurable[F t] (fun ω : Ω => W ω s.val) :=
    (hW.adapted s.val).mono (F.mono s.property) le_rfl
  letI : MeasurableSpace Ω := F t
  exact Measurable.of_eval hcoord

private theorem generic_canonical_response_adapted
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    Measurable[F t] (fun ω : Ω => canonicalResponseMap h hp z hz f L hf hh (W ω) t) := by
  exact (canonicalResponse_measurable_natural h hp z hz f L hf hh t).comp
    (generic_brownian_path_measurable_past μ F W hW t)

private theorem generic_canonical_stopped_response_adapted
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (t : ℝ≥0) :
    Measurable[F t] (fun ω : Ω => canonicalStoppedPath h hp z hz f L hf hh b (W ω) t) := by
  exact (canonicalStoppedPath_measurable_natural h hp z hz f L hf hh b hzb t).comp
    (generic_brownian_path_measurable_past μ F W hW t)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
