module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.BackwardEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.InverseComposition
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ExactCoefficients

/-! Actual transformed Green generator and reflecting contact coefficient.
Existing exact source drift/variance matches are consumed, not assumed. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private theorem actualGreen_inverse_hasDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : z∈rawTargetInterior p a b ha hb hnoise) :
    HasDerivAt (fun y => actualGreenValue p (cappedRawInverse p a b ha hb hnoise y))
      (deriv (actualGreenValue p) (cappedRawInverse p a b ha hb hnoise z)*
        deriv (cappedRawInverse p a b ha hb hnoise) z) z := by
  have hAmp : ∀ y∈Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) y :=
    fun y hy => actual_amplitude_pos_of_raw_noise p y (hnoise y hy)
  have hu := actualGreenValue_hasDerivAt p a b ha hb hAmp _
    (cappedRawInverse_mem_open_source p a b ha hb hnoise z hz)
  have hg := cappedRawInverse_hasDerivAt p a b ha hb hnoise z hz
  convert hu.comp z hg using 1
  · funext y
    rfl
  · rw [hu.deriv,hg.deriv]

private theorem actualGreen_inverse_hasSecondDerivAt (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : z∈rawTargetInterior p a b ha hb hnoise) :
    HasDerivAt (deriv (fun y => actualGreenValue p (cappedRawInverse p a b ha hb hnoise y)))
      (deriv (deriv (actualGreenValue p)) (cappedRawInverse p a b ha hb hnoise z)*
          (deriv (cappedRawInverse p a b ha hb hnoise) z)^2+
        deriv (actualGreenValue p) (cappedRawInverse p a b ha hb hnoise z)*
          deriv (deriv (cappedRawInverse p a b ha hb hnoise)) z) z := by
  have hAmp : ∀ y∈Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) y :=
    fun y hy => actual_amplitude_pos_of_raw_noise p y (hnoise y hy)
  have hu := actualGreenValue_hasSecondDerivAt p a b ha hb hAmp _
    (cappedRawInverse_mem_open_source p a b ha hb hnoise z hz)
  have hg := cappedRawInverse_hasDerivAt p a b ha hb hnoise z hz
  have hgg := cappedRawInverse_has_second_derivative p a b ha hb hnoise z hz
  have hd := (hu.comp z hg).mul hgg
  rw [←hu.deriv,←hgg.deriv,←hg.deriv] at hd
  have hd' : HasDerivAt (fun y => deriv (actualGreenValue p)
      (cappedRawInverse p a b ha hb hnoise y)*deriv (cappedRawInverse p a b ha hb hnoise) y)
      (deriv (deriv (actualGreenValue p)) (cappedRawInverse p a b ha hb hnoise z)*
          (deriv (cappedRawInverse p a b ha hb hnoise) z)^2+
        deriv (actualGreenValue p) (cappedRawInverse p a b ha hb hnoise z)*
          deriv (deriv (cappedRawInverse p a b ha hb hnoise)) z) z := by
    convert hd using 1
    · funext y
      rfl
    · simp only [Function.comp_def]
      ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
  exact (actualGreen_inverse_hasDerivAt p a b ha hb hnoise y hy).deriv

private theorem actualGreen_inverse_generator (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : z∈Icc (-1:ℝ) (lampertiChart p 0)) :
    deriv (fun y => actualGreenValue p (cappedRawInverse p a b ha hb hnoise y)) z*transformedDrift p z+
      deriv (deriv (fun y => actualGreenValue p (cappedRawInverse p a b ha hb hnoise y))) z/2 = -1 := by
  have hzJ := physical_image_inside_raw_open_image p a b ha hb hnoise hz
  rw [(actualGreen_inverse_hasDerivAt p a b ha hb hnoise z hzJ).deriv,
    (actualGreen_inverse_hasSecondDerivAt p a b ha hb hnoise z hzJ).deriv]
  have he := cappedRawInverse_source_agreement p a b ha hb hnoise z hz
  rw [he]
  have hm := source_C2_drift_match p a b ha hb hnoise z hz
  have hv := source_C2_variance_match p a b ha hb hnoise z hz
  have hAmp : ∀ y∈Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) y :=
    fun y hy => actual_amplitude_pos_of_raw_noise p y (hnoise y hy)
  have hx := source_inverse_physical_range p z hz
  have hu := actualGreenValue_backward_equation p a b ha hb hAmp (inverseChart p z)
    ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  calc
    _ = deriv (actualGreenValue p) (inverseChart p z)*
        (deriv (cappedRawInverse p a b ha hb hnoise) z*transformedDrift p z+
          deriv (deriv (cappedRawInverse p a b ha hb hnoise)) z/2)+
      deriv (deriv (actualGreenValue p)) (inverseChart p z)*
        (deriv (cappedRawInverse p a b ha hb hnoise) z)^2/2 := by ring
    _ = _ := by
      rw [hm,hv]
      convert hu using 1 <;> ring

private theorem actualGreen_inverse_neumann (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ))) :
    deriv (fun y => actualGreenValue p (cappedRawInverse p a b ha hb hnoise y)) (-1)=0 := by
  have hbound : -1≤lampertiChart p 0 := by
    have h := (lampertiChart_strictMono p).monotone (show (-1:ℝ)≤0 by norm_num)
    rwa [lampertiChart_left] at h
  have hz := physical_image_inside_raw_open_image p a b ha hb hnoise ⟨le_rfl,hbound⟩
  rw [(actualGreen_inverse_hasDerivAt p a b ha hb hnoise (-1) hz).deriv,
    cappedRawInverse_source_agreement p a b ha hb hnoise (-1) ⟨le_rfl,hbound⟩,inverseChart_left]
  have hAmp : ∀ y∈Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) y :=
    fun y hy => actual_amplitude_pos_of_raw_noise p y (hnoise y hy)
  rw [actualGreenValue_neumann p a b ha hb hAmp,zero_mul]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
