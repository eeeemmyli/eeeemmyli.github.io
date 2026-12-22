module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.OuterPrimitive
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.CappedInverse

/-! Global continuity of the auxiliary Green composite, including its outer
caps, follows from CLOSED-padding continuity of the actual Green function.
No differentiability at a cap is claimed. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private theorem actual_potential_continuousOn_closed (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContinuousOn (CurieWeiss.exactPotential p.N (beta p)) (Icc a b) := by
  have hab : a≤b := by linarith
  have hc := (actual_potential_slope_contDiffOn p a b hpos 0).continuousOn
  have hi : IntervalIntegrable (fun y : ℝ => -CurieWeiss.exactDrift p.N (beta p) y /
      CurieWeiss.exactAmplitude p.N (beta p) y) volume a b :=
    (hc.mono (show uIcc a b⊆Icc a b by rw [uIcc_of_le hab])).intervalIntegrable
  have H := intervalIntegral.continuousOn_primitive_interval' hi
    (show (0:ℝ)∈uIcc a b by rw [uIcc_of_le hab];constructor <;> linarith)
  change ContinuousOn (fun x : ℝ => ∫ y in (0:ℝ)..x,
    -CurieWeiss.exactDrift p.N (beta p) y / CurieWeiss.exactAmplitude p.N (beta p) y) (Icc a b)
  simpa only [uIcc_of_le hab] using H

private theorem actualGreenDensity_continuousOn_closed (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContinuousOn (actualGreenDensity p) (Icc a b) := by
  have hc : ContinuousOn (CurieWeiss.exactAmplitude p.N (beta p)) (Icc a b) :=
    (CurieWeiss.continuous_exactAmplitude p.N (beta p)).continuousOn
  have hV : ContinuousOn (fun x : ℝ => -((p.N:ℝ)*CurieWeiss.exactPotential p.N (beta p) x)) (Icc a b) :=
    (continuousOn_const.mul (actual_potential_continuousOn_closed p a b ha hb hpos)).neg
  exact (hc.inv₀ (fun x hx => (hpos x hx).ne')).mul
    (Real.continuous_exp.comp_continuousOn hV)

private theorem actualGreenInnerMass_continuousOn_closed (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContinuousOn (actualGreenInnerMass p) (Icc a b) := by
  have hab : a≤b := by linarith
  have hc := actualGreenDensity_continuousOn_closed p a b ha hb hpos
  have hi : IntervalIntegrable (actualGreenDensity p) volume a b :=
    (hc.mono (show uIcc a b⊆Icc a b by rw [uIcc_of_le hab])).intervalIntegrable
  have H := intervalIntegral.continuousOn_primitive_interval' hi
    (show (-1:ℝ)∈uIcc a b by rw [uIcc_of_le hab];constructor <;> linarith)
  change ContinuousOn (fun x : ℝ => ∫ y in (-1:ℝ)..x,actualGreenDensity p y) (Icc a b)
  simpa only [uIcc_of_le hab] using H

private theorem actualGreenValue_continuousOn_closed (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContinuousOn (actualGreenValue p) (Icc a b) := by
  have hab : a≤b := by linarith
  have hV : ContinuousOn (fun x : ℝ => (p.N:ℝ)*CurieWeiss.exactPotential p.N (beta p) x) (Icc a b) :=
    continuousOn_const.mul (actual_potential_continuousOn_closed p a b ha hb hpos)
  have hc : ContinuousOn (actualGreenScaleMass p) (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hV).mul
      (actualGreenInnerMass_continuousOn_closed p a b ha hb hpos)
  have hi : IntervalIntegrable (actualGreenScaleMass p) volume a b :=
    (hc.mono (show uIcc a b⊆Icc a b by rw [uIcc_of_le hab])).intervalIntegrable
  have H := intervalIntegral.continuousOn_primitive_interval' hi
    (show (0:ℝ)∈uIcc a b by rw [uIcc_of_le hab];constructor <;> linarith)
  have H' : ContinuousOn (fun x : ℝ => -∫ y in (0:ℝ)..x,actualGreenScaleMass p y) (Icc a b) := by
    have hneg := H.neg
    change ContinuousOn (fun x : ℝ => -∫ y in (0:ℝ)..x,actualGreenScaleMass p y) (uIcc a b) at hneg
    rw [uIcc_of_le hab] at hneg
    exact hneg
  have he : (fun x : ℝ => (p.N:ℝ)*(-∫ y in (0:ℝ)..x,actualGreenScaleMass p y))=actualGreenValue p := by
    funext x
    rw [←intervalIntegral.integral_symm]
    rfl
  rw [←he]
  exact continuousOn_const.mul H'

private theorem actualGreenValue_inverse_continuous (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ))) :
    Continuous (fun z : ℝ => actualGreenValue p (cappedRawInverse p a b ha hb hnoise z)) := by
  have hAmp : ∀ y∈Icc a b,0<CurieWeiss.exactAmplitude p.N (beta p) y :=
    fun y hy => actual_amplitude_pos_of_raw_noise p y (hnoise y hy)
  have hu := (actualGreenValue_continuousOn_closed p a b ha hb hAmp).domRestrict
  have hg : Continuous (fun z : ℝ =>
      (⟨cappedRawInverse p a b ha hb hnoise z,
        (cappedRawInverse_characterization p a b ha hb hnoise z).1⟩ : Icc a b)) := by
    apply Continuous.subtype_mk
    exact cappedRawInverse_continuous p a b ha hb hnoise
  exact hu.comp hg

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
