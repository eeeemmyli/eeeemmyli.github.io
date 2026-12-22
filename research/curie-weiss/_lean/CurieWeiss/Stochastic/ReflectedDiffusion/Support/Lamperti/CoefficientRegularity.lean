module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ZeroRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.Compact

/-! Exact finite-N coefficient regularity for the source interval.
Every minimum and Lipschitz constant here may depend on the fixed parameter p.
No uniform-in-N bound, projected extension or stochastic existence is asserted. -/
set_option autoImplicit false
open CurieWeiss.Physical Set Filter
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem actual_drift_contDiff (p : Parameters) (n : WithTop ℕ∞) :
    ContDiff ℝ n (CurieWeiss.exactDrift p.N (beta p)) := by
  unfold CurieWeiss.exactDrift CurieWeiss.upwardExtension CurieWeiss.downwardExtension
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := intros; first | exact (Real.cosh_pos _).ne' | norm_num)

private theorem actual_amplitude_contDiff (p : Parameters) (n : WithTop ℕ∞) :
    ContDiff ℝ n (CurieWeiss.exactAmplitude p.N (beta p)) := by
  unfold CurieWeiss.exactAmplitude CurieWeiss.upwardExtension CurieWeiss.downwardExtension
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := intros; first | exact (Real.cosh_pos _).ne' | norm_num)

private theorem actual_amplitude_compact_positive (p : Parameters) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (-1 : ℝ) 0,
      c ≤ CurieWeiss.exactAmplitude p.N (beta p) x := by
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 0)).exists_isMinOn
    ⟨0, by norm_num⟩ (CurieWeiss.continuous_exactAmplitude p.N (beta p)).continuousOn
  refine ⟨CurieWeiss.exactAmplitude p.N (beta p) x, ?_, ?_⟩
  · exact CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hx.1 (by linarith [hx.2])
  · exact hm

private theorem actual_noise_contDiffAt (p : Parameters) (n : WithTop ℕ∞)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    ContDiffAt ℝ n (fun y => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ))) x := by
  have ha := (actual_amplitude_contDiff p n).contDiffAt (x := x)
  have hi : ContDiffAt ℝ n (fun y => 2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ)) x :=
    (contDiffAt_const.mul ha).div_const (p.N : ℝ)
  apply hi.sqrt
  exact (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hx.1 (by linarith [hx.2])))
    (Nat.cast_pos.mpr p.N_pos)).ne'

private theorem actual_noise_contDiffOn (p : Parameters) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun y => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ)))
      (Icc (-1 : ℝ) 0) :=
  fun x hx => (actual_noise_contDiffAt p n x hx).contDiffWithinAt

private theorem actual_noise_pos (p : Parameters) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    0 < Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ)) := by
  apply Real.sqrt_pos.mpr
  exact div_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hx.1 (by linarith [hx.2])))
    (Nat.cast_pos.mpr p.N_pos)

private theorem actual_noise_compact_positive (p : Parameters) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (-1 : ℝ) 0,
      c ≤ Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ)) := by
  have hc := (actual_noise_contDiffOn p (1 : WithTop ℕ∞)).continuousOn
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 0)).exists_isMinOn
    ⟨0, by norm_num⟩ hc
  exact ⟨_, actual_noise_pos p x hx, hm⟩

private theorem actual_drift_compact_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzOnWith C (CurieWeiss.exactDrift p.N (beta p)) (Icc (-1 : ℝ) 0) :=
  (actual_drift_contDiff p (1 : WithTop ℕ∞)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-1 : ℝ) 0) isCompact_Icc

private theorem actual_noise_compact_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzOnWith C
      (fun y => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ)))
      (Icc (-1 : ℝ) 0) :=
  (actual_noise_contDiffOn p (1 : WithTop ℕ∞)).exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-1 : ℝ) 0) isCompact_Icc

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
