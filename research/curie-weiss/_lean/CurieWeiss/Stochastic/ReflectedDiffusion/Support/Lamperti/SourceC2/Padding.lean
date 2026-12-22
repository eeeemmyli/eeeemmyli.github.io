module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.CoefficientRegularity
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! A positive OPEN neighborhood of the closed physical interval for the
unprojected finite-N noise. Padding depends on fixed original p; no uniform
parameter bound is asserted. -/
set_option autoImplicit false
open CurieWeiss.Physical Set
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem raw_noise_continuous (p : Parameters) :
    Continuous (fun x : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))) := by
  exact Real.continuous_sqrt.comp
    ((continuous_const.mul (actual_amplitude_contDiff p (0 : WithTop ℕ∞)).continuous).div_const _)

private theorem raw_noise_positive_padding (p : Parameters) :
    ∃ a b : ℝ, a < -1 ∧ 0 < b ∧ ∀ x ∈ Icc a b,
      0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ)) := by
  let U : Set ℝ := {x | 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))}
  have hU : IsOpen U := isOpen_lt continuous_const (raw_noise_continuous p)
  obtain ⟨r,hr,hleft⟩ := Metric.isOpen_iff.mp hU (-1) (actual_noise_pos p (-1) (by norm_num))
  obtain ⟨q,hq,hright⟩ := Metric.isOpen_iff.mp hU 0 (actual_noise_pos p 0 (by norm_num))
  refine ⟨-1-r/2,q/2,by linarith,by positivity,?_⟩
  intro x hx
  by_cases hl : x < -1
  · apply hleft
    change dist x (-1 : ℝ) < r
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith [hx.1]
  · by_cases hu : 0 < x
    · apply hright
      change dist x (0 : ℝ) < q
      rw [Real.dist_eq, sub_zero, abs_of_pos hu]
      linarith [hx.2]
    · exact actual_noise_pos p x ⟨le_of_not_gt hl,le_of_not_gt hu⟩

private theorem raw_noise_contDiffAt_of_pos (p : Parameters) (n : WithTop ℕ∞)
    (x : ℝ) (hx : 0 < Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N : ℝ))) :
    ContDiffAt ℝ n (fun y : ℝ => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N : ℝ))) x := by
  apply (((contDiffAt_const.mul (actual_amplitude_contDiff p n).contDiffAt).div_const (p.N : ℝ)).sqrt)
  exact (Real.sqrt_pos.mp hx).ne'

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
