module

import CurieWeiss.Canonical.Interface
import CurieWeiss.PotentialCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Private source-specific finite-N zero-point checks for the Lamperti route.
No projected global coefficient, stochastic process or SDE is defined here. -/
set_option autoImplicit false
open CurieWeiss.Physical Filter
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private lemma even_hasDerivAt_zero (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0)
    (heven : ∀ x : ℝ, f (-x) = f x) : HasDerivAt f 0 0 := by
  have hd := hf.hasDerivAt
  have hneg : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa only [neg_zero] using hd
  have hc := hneg.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
  have hs : HasDerivAt f ((deriv f 0) * (-1)) 0 := by
    apply hc.congr_of_eventuallyEq
    exact Eventually.of_forall fun x => (heven x).symm
  have hz : deriv f 0 = 0 := by
    have h := hd.unique hs
    linarith
  simpa only [hz] using hd

private lemma actual_drift_zero (p : Parameters) :
    CurieWeiss.exactDrift p.N (beta p) 0 = 0 := by
  have h := CurieWeiss.exactDrift_odd p.N (beta p) 0
  simp only [neg_zero] at h
  linarith

private lemma actual_amplitude_zero (p : Parameters) :
    CurieWeiss.exactAmplitude p.N (beta p) 0 = 1 + Real.tanh (beta p / (p.N : ℝ)) := by
  rw [CurieWeiss.exactAmplitude_expansion p.N (beta p) 0 p.N_pos]
  simp only [sub_zero, zero_add, zero_sub, add_zero, one_mul, mul_neg, Real.tanh_neg,
    div_eq_mul_inv, one_mul]
  ring

private lemma actual_amplitude_hasDerivAt_zero (p : Parameters) :
    HasDerivAt (CurieWeiss.exactAmplitude p.N (beta p)) 0 0 := by
  apply even_hasDerivAt_zero
  · unfold CurieWeiss.exactAmplitude CurieWeiss.upwardExtension CurieWeiss.downwardExtension
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop (disch := first | exact (Real.cosh_pos _).ne' | norm_num)
  · exact CurieWeiss.exactAmplitude_even p.N (beta p)

private lemma actual_noise_hasDerivAt_zero (p : Parameters) :
    HasDerivAt (fun x : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ))) 0 0 := by
  have ha := actual_amplitude_hasDerivAt_zero p
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hp : 0 < CurieWeiss.exactAmplitude p.N (beta p) 0 :=
    CurieWeiss.exactAmplitude_pos p.N (beta p) 0 p.N_pos (by norm_num) (by norm_num)
  have hinner : HasDerivAt (fun x : ℝ => 2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ)) 0 0 := by
    simpa only [mul_zero, zero_div] using (ha.const_mul 2).div_const (p.N : ℝ)
  have hs := hinner.sqrt (ne_of_gt (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp) hn))
  simpa only [zero_div] using hs

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
