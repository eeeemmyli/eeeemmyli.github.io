module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.InverseChart
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact typed Lamperti drift. The derivative in its leaf is that of the
unprojected source noise at a physical point, where smoothness is proved.
No derivative of the lower-projected noise at its kink is used. Constants
may depend on fixed p; no reflected solution or Ito identity is asserted. -/
set_option autoImplicit false
open CurieWeiss.Physical Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem inverseChart_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzWith C (inverseChart p) := by
  obtain ⟨C,hC,hbound⟩ := actual_projected_noise_upper p
  have hb : ∀ y : ℝ, ‖deriv (inverseChart p) y‖ ≤ C := by
    intro y
    rw [(inverseChart_hasDerivAt p y).deriv, Real.norm_eq_abs,
      abs_of_pos (projected_noise_everywhere_positive p (inverseChart p y))]
    exact hbound (inverseChart p y)
  refine ⟨⟨C,hC.le⟩, ?_⟩
  apply lipschitzWith_of_nnNorm_deriv_le (fun y => (inverseChart_hasDerivAt p y).differentiableAt)
  intro y
  exact_mod_cast hb y

private def leafTransformedDrift (p : Parameters) (x : Icc (-1 : ℝ) 0) : ℝ :=
  CurieWeiss.exactDrift p.N (beta p) x.val /
      Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x.val / (p.N : ℝ)) -
    deriv (fun y : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ))) x.val / 2

private theorem leafTransformedDrift_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzWith C (leafTransformedDrift p) := by
  have hf : ContDiffOn ℝ 1 (fun x : ℝ =>
      CurieWeiss.exactDrift p.N (beta p) x /
        Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ)) -
      deriv (fun y : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ))) x / 2)
      (Icc (-1 : ℝ) 0) := by
    intro x hx
    have hb := (actual_drift_contDiff p (1 : WithTop ℕ∞)).contDiffAt (x := x)
    have hs := actual_noise_contDiffAt p (1 : WithTop ℕ∞) x hx
    have hd : ContDiffAt ℝ 1
        (deriv (fun y : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ)))) x :=
      (actual_noise_contDiffAt p (2 : WithTop ℕ∞) x hx).derivWithin (by norm_num)
    exact ((hb.div hs (actual_noise_pos p x hx).ne').sub (hd.div_const 2)).contDiffWithinAt
  obtain ⟨C,hC⟩ := hf.exists_lipschitzOnWith (by norm_num) (convex_Icc (-1 : ℝ) 0) isCompact_Icc
  refine ⟨C, ?_⟩
  have he : ((Icc (-1 : ℝ) 0).domRestrict (fun x : ℝ =>
      CurieWeiss.exactDrift p.N (beta p) x /
        Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ)) -
      deriv (fun y : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ))) x / 2)) =
      leafTransformedDrift p := by funext x; rfl
  have h := hC.to_restrict
  rw [he] at h
  exact h

private theorem leafTransformedDrift_zero (p : Parameters) :
    leafTransformedDrift p ⟨0,by norm_num⟩ = 0 := by
  change CurieWeiss.exactDrift p.N (beta p) 0 /
      Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) 0 / (p.N : ℝ)) -
    deriv (fun y : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ))) 0 / 2 = 0
  rw [actual_drift_zero p, (actual_noise_hasDerivAt_zero p).deriv]
  simp

private def transformedDrift (p : Parameters) (z : ℝ) : ℝ :=
  leafTransformedDrift p (projIcc (-1 : ℝ) 0 (by norm_num) (inverseChart p z))

private theorem transformedDrift_lipschitz (p : Parameters) :
    ∃ C : ℝ≥0, LipschitzWith C (transformedDrift p) := by
  obtain ⟨C,hC⟩ := leafTransformedDrift_lipschitz p
  obtain ⟨D,hD⟩ := inverseChart_lipschitz p
  refine ⟨C*D, ?_⟩
  have h := hC.comp ((LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 0)).comp hD)
  have he : (leafTransformedDrift p ∘ (projIcc (-1 : ℝ) 0 (by norm_num) ∘ inverseChart p)) =
      transformedDrift p := by funext x; rfl
  rw [he] at h
  simpa only [one_mul] using h

private theorem transformedDrift_source_identity (p : Parameters) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    transformedDrift p (lampertiChart p x) =
      CurieWeiss.exactDrift p.N (beta p) x /
        Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) x / (p.N : ℝ)) -
      deriv (fun y : ℝ => Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) y / (p.N : ℝ))) x / 2 := by
  unfold transformedDrift
  rw [inverseChart_chart, projIcc_of_mem _ hx]
  rfl

private theorem transformedDrift_above_upper (p : Parameters) (z : ℝ) (hz : lampertiChart p 0 ≤ z) :
    transformedDrift p z = 0 := by
  have hx : 0 ≤ inverseChart p z := by
    have h := (inverseChart_strictMono p).monotone hz
    simpa only [inverseChart_chart] using h
  unfold transformedDrift
  rw [projIcc_of_right_le _ hx]
  exact leafTransformedDrift_zero p

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
