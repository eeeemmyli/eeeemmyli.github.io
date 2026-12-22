module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.Padding
import CurieWeiss.PotentialCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Exact finite-N potential on a genuine unprojected positive padding.
The physical reflecting endpoint -1 is an INTERIOR point of this domain.
Padding constants depend on fixed p; no uniform parameter bound is asserted. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
open Lamperti
noncomputable section

private theorem actual_amplitude_pos_of_raw_noise (p : Parameters) (x : ℝ)
    (hx : 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))) :
    0 < CurieWeiss.exactAmplitude p.N (beta p) x := by
  have hr := Real.sqrt_pos.mp hx
  have hN : (0 : ℝ) < p.N := Nat.cast_pos.mpr p.N_pos
  by_contra! ha
  have hn : 2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha) hN.le
  exact (not_lt_of_ge hn) hr

private theorem actual_amplitude_positive_padding (p : Parameters) :
    ∃ a b : ℝ, a < -1 ∧ 0 < b ∧
      ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x := by
  obtain ⟨a,b,ha,hb,hpos⟩ := raw_noise_positive_padding p
  exact ⟨a,b,ha,hb,fun x hx => actual_amplitude_pos_of_raw_noise p x (hpos x hx)⟩

private theorem actual_potential_slope_contDiffOn (p : Parameters) (a b : ℝ)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun x : ℝ =>
      -CurieWeiss.exactDrift p.N (beta p) x / CurieWeiss.exactAmplitude p.N (beta p) x)
      (Icc a b) := by
  exact (actual_drift_contDiff p n).contDiffOn.neg.div
    (actual_amplitude_contDiff p n).contDiffOn (fun x hx => (hpos x hx).ne')

private theorem actual_potential_slope_intervalIntegrable (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    IntervalIntegrable (fun y : ℝ =>
      -CurieWeiss.exactDrift p.N (beta p) y / CurieWeiss.exactAmplitude p.N (beta p) y)
      volume 0 x := by
  have hzero : (0 : ℝ) ∈ Icc a b := ⟨by linarith,hb.le⟩
  have hsub : uIcc (0 : ℝ) x ⊆ Icc a b :=
    uIcc_subset_Icc hzero ⟨hx.1.le,hx.2.le⟩
  exact ((actual_potential_slope_contDiffOn p a b hpos 0).continuousOn.mono hsub).intervalIntegrable

private theorem actual_potential_hasDerivAt_padding (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (CurieWeiss.exactPotential p.N (beta p))
      (-CurieWeiss.exactDrift p.N (beta p) x / CurieWeiss.exactAmplitude p.N (beta p) x) x := by
  have hc := actual_potential_slope_contDiffOn p a b hpos 0
  have ho := hc.continuousOn.mono Ioo_subset_Icc_self
  have hat : ContinuousAt (fun y : ℝ =>
      -CurieWeiss.exactDrift p.N (beta p) y / CurieWeiss.exactAmplitude p.N (beta p) y) x :=
    (CurieWeiss.continuous_exactDrift p.N (beta p)).continuousAt.neg.div
      (CurieWeiss.continuous_exactAmplitude p.N (beta p)).continuousAt
      (hpos x ⟨hx.1.le,hx.2.le⟩).ne'
  exact intervalIntegral.integral_hasDerivAt_right
    (actual_potential_slope_intervalIntegrable p a b ha hb hpos x hx)
    (ho.stronglyMeasurableAtFilter isOpen_Ioo x hx) hat

private theorem actual_potential_contDiffOn_two_padding (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    ContDiffOn ℝ 2 (CurieWeiss.exactPotential p.N (beta p)) (Ioo a b) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (actual_potential_hasDerivAt_padding p a b ha hb hpos x hx).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · exact ((actual_potential_slope_contDiffOn p a b hpos 1).mono Ioo_subset_Icc_self).congr
      (fun x hx => (actual_potential_hasDerivAt_padding p a b ha hb hpos x hx).deriv)

private theorem actual_potential_hasDerivAt_reflecting_endpoint (p : Parameters)
    (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hpos : ∀ x ∈ Icc a b, 0 < CurieWeiss.exactAmplitude p.N (beta p) x) :
    HasDerivAt (CurieWeiss.exactPotential p.N (beta p))
      (-CurieWeiss.exactDrift p.N (beta p) (-1) /
        CurieWeiss.exactAmplitude p.N (beta p) (-1)) (-1) :=
  actual_potential_hasDerivAt_padding p a b ha hb hpos (-1) ⟨ha,by linarith⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
