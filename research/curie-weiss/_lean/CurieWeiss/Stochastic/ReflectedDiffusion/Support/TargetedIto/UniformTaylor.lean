module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.AmbientTaylor
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Compact-state uniform C2 Taylor error. Ambient C2 at every physical state
is retained, including both endpoints. Constants are for the fixed compact
interval/test function; no uniform near-critical constant is claimed. -/
set_option autoImplicit false
open Set
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem ambient_C2_second_derivative_continuousOn (F : ℝ → ℝ) (a b : ℝ)
    (hF : ∀ r∈Icc a b,ContDiffAt ℝ 2 F r) :
    ContinuousOn (deriv (deriv F)) (Icc a b) := by
  intro r hr
  have H1 : ContDiffAt ℝ 1 (deriv F) r := (hF r hr).derivWithin (by norm_num)
  have H0 : ContDiffAt ℝ 0 (deriv (deriv F)) r := H1.derivWithin (by norm_num)
  exact H0.continuousAt.continuousWithinAt

private theorem ambient_C2_uniform_taylor_error (F : ℝ → ℝ) (a b : ℝ)
    (hF : ∀ r∈Icc a b,ContDiffAt ℝ 2 F r) :
    ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧ ∀ x∈Icc a b,∀ y∈Icc a b,
      |y-x|<δ →
      |F y-F x-deriv F x*(y-x)-deriv (deriv F) x*(y-x)^2/2|≤ε*(y-x)^2/2 := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (ambient_C2_second_derivative_continuousOn F a b hF).domRestrict
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy
  have hsub : uIcc x y ⊆ Icc a b := by
    intro r hr
    exact ⟨(le_min hx.1 hy.1).trans hr.1,hr.2.trans (max_le hx.2 hy.2)⟩
  apply ambient_C2_taylor_oscillation_bound F x y ε (fun r hr => hF r (hsub hr))
  intro r hr
  have hrcl : r∈uIcc x y := ⟨hr.1.le,hr.2.le⟩
  have hrK := hsub hrcl
  have hdist : dist (⟨r,hrK⟩ : Icc a b) ⟨x,hx⟩ < δ := by
    change dist r x<δ
    rw [dist_comm r x]
    exact (Real.dist_left_le_of_mem_uIcc hrcl).trans_lt
      (show dist x y<δ by simpa only [Real.dist_eq,abs_sub_comm] using hxy)
  have H := hmod hdist
  change dist (deriv (deriv F) r) (deriv (deriv F) x)<ε at H
  exact (show |deriv (deriv F) r-deriv (deriv F) x|<ε by
    simpa only [Real.dist_eq] using H).le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
