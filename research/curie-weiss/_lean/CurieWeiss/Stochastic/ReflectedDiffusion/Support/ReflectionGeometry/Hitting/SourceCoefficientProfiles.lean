module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourcePhysicalProperties
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.Padding

/-! Actual bounded continuous raw-adapted source coefficient/test profiles.
All bounds are deterministic over EVERY driving path; constants may depend
on fixed p and the test. No uniform-in-parameter constant or SDE premise. -/
set_option autoImplicit false
open Set MeasureTheory CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paper_physical_test_continuous (p : Parameters) (i : Initial p)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1:ℝ) 0)) (W : C(ℝ≥0,ℝ)) :
    Continuous (fun t : ℝ≥0 => F (paperStoppedPhysicalMap p i W t)) := by
  have hc : Continuous (fun x : Icc (-1:ℝ) 0 => F x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  have hx : Continuous (fun t : ℝ≥0 =>
      (⟨paperStoppedPhysicalMap p i W t,paperStoppedPhysicalMap_range p i W t⟩ : Icc (-1:ℝ) 0)) := by
    apply Continuous.subtype_mk
    exact (paperStoppedPhysicalMap p i W).continuous
  exact hc.comp hx

private theorem paper_physical_test_measurable_natural (p : Parameters) (i : Initial p)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1:ℝ) 0)) (t : ℝ≥0) :
    Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => F (paperStoppedPhysicalMap p i W t)) := by
  have hc : Continuous (fun x : Icc (-1:ℝ) 0 => F x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  have hx : Measurable[actualBrownianNatural t] (fun W : C(ℝ≥0,ℝ) =>
      (⟨paperStoppedPhysicalMap p i W t,paperStoppedPhysicalMap_range p i W t⟩ : Icc (-1:ℝ) 0)) := by
    apply Measurable.subtype_mk
    exact paperStoppedPhysicalMap_measurable_natural p i t
  exact hc.measurable.comp hx

private theorem paper_physical_test_bounded (p : Parameters) (i : Initial p)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1:ℝ) 0)) :
    ∃ C : ℝ, 0<C ∧ ∀ W : C(ℝ≥0,ℝ), ∀ t : ℝ≥0,
      |F (paperStoppedPhysicalMap p i W t)|≤C := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 0)).exists_isMaxOn
    ⟨0,by norm_num⟩ hF.abs
  refine ⟨|F x|+1,by positivity,?_⟩
  intro W t
  exact (hmax (paperStoppedPhysicalMap_range p i W t)).trans (by linarith)

private theorem paper_source_sigma_profile (p : Parameters) (i : Initial p) :
    (∀ W : C(ℝ≥0,ℝ), Continuous (fun t : ℝ≥0 => Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i W t)/(p.N:ℝ)))) ∧
    (∀ t : ℝ≥0, Measurable[actualBrownianNatural t] (fun W : C(ℝ≥0,ℝ) => Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i W t)/(p.N:ℝ)))) ∧
    ∃ C : ℝ, 0<C ∧ ∀ W : C(ℝ≥0,ℝ), ∀ t : ℝ≥0, |Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i W t)/(p.N:ℝ))|≤C := by
  exact ⟨paper_physical_test_continuous p i _ (raw_noise_continuous p).continuousOn,
    paper_physical_test_measurable_natural p i _ (raw_noise_continuous p).continuousOn,
    paper_physical_test_bounded p i _ (raw_noise_continuous p).continuousOn⟩

private theorem paper_source_test_noise_profile (p : Parameters) (i : Initial p)
    (F : ℝ → ℝ) (hF : ContinuousOn (deriv F) (Icc (-1:ℝ) 0)) :
    (∀ W : C(ℝ≥0,ℝ), Continuous (fun t : ℝ≥0 =>
      deriv F (paperStoppedPhysicalMap p i W t)*Real.sqrt
        (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i W t)/(p.N:ℝ)))) ∧
    (∀ t : ℝ≥0, Measurable[actualBrownianNatural t] (fun W : C(ℝ≥0,ℝ) =>
      deriv F (paperStoppedPhysicalMap p i W t)*Real.sqrt
        (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i W t)/(p.N:ℝ)))) ∧
    ∃ C : ℝ, 0<C ∧ ∀ W : C(ℝ≥0,ℝ), ∀ t : ℝ≥0,
      |deriv F (paperStoppedPhysicalMap p i W t)*Real.sqrt
        (2*CurieWeiss.exactAmplitude p.N (beta p) (paperStoppedPhysicalMap p i W t)/(p.N:ℝ))|≤C := by
  have htest : ContinuousOn (fun x : ℝ => deriv F x*Real.sqrt
      (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N:ℝ))) (Icc (-1:ℝ) 0) :=
    hF.mul (raw_noise_continuous p).continuousOn
  exact ⟨paper_physical_test_continuous p i _ htest,
    paper_physical_test_measurable_natural p i _ htest,
    paper_physical_test_bounded p i _ htest⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
