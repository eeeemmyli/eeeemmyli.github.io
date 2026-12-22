module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedPrefixWindow
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Actual dyadic strict-stop increment telescopes converge pathwise to the
bounded-time increment. The only error is one actual path increment over a
cell of length at most the mesh. No optional stopping or τ finiteness. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem actual_stopped_dyadic_increment_endpoint (G : C(ℝ≥0,ℝ))
    (T : ℝ≥0) (τ : ℝ≥0∞) (n : ℕ) :
    ∃ q : ℝ≥0, q≤T ∧ boundedStopClock τ T≤q ∧ q≤boundedStopClock τ T+dyadicStepWidth T n ∧
      (∑ i : Fin (2^n),if ((dyadicLeft T n i).val : ℝ≥0∞)<τ
        then G ((dyadicLeft T n i).val+dyadicStepWidth T n)-G (dyadicLeft T n i).val else 0)=
        G q-G 0 := by
  obtain ⟨m,hm,hsum,hlo,hhi⟩ :=
    stopped_uniform_grid_endpoint G (dyadicStepWidth T n) τ (2^n)
  rw [actual_dyadic_clock_total] at hlo hhi
  have hqT : (m:ℝ≥0)*dyadicStepWidth T n≤T := by
    calc
      _ ≤ ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_le
      _ = T := actual_dyadic_clock_total T n
  refine ⟨(m:ℝ≥0)*dyadicStepWidth T n,hqT,hlo,hhi,?_⟩
  have he (k : ℕ) : (k:ℝ≥0)*dyadicStepWidth T n+dyadicStepWidth T n=
      ((k+1:ℕ):ℝ≥0)*dyadicStepWidth T n := by push_cast; ring
  change (∑ i : Fin (2^n),if (((i.val:ℝ≥0)*dyadicStepWidth T n):ℝ≥0∞)<τ
    then G ((i.val:ℝ≥0)*dyadicStepWidth T n+dyadicStepWidth T n)-
      G ((i.val:ℝ≥0)*dyadicStepWidth T n) else 0)=_
  simp_rw [he]
  let F : ℕ → ℝ := fun k => if (((k:ℝ≥0)*dyadicStepWidth T n):ℝ≥0∞)<τ
    then G (((k+1:ℕ):ℝ≥0)*dyadicStepWidth T n)-G ((k:ℝ≥0)*dyadicStepWidth T n) else 0
  change (∑ i : Fin (2^n),F i.val)=_
  rw [Fin.sum_univ_eq_sum_range]
  exact hsum

private theorem actual_stopped_dyadic_increment_tendsto (G : C(ℝ≥0,ℝ))
    (T : ℝ≥0) (τ : ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∑ i : Fin (2^n),if ((dyadicLeft T n i).val : ℝ≥0∞)<τ
      then G ((dyadicLeft T n i).val+dyadicStepWidth T n)-G (dyadicLeft T n i).val else 0)
      atTop (𝓝 (G (boundedStopClock τ T)-G 0)) := by
  have hc : UniformContinuousOn G (Icc (0:ℝ≥0) T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous G.continuous.continuousOn
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hcost⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  have hmesh : ∀ᶠ n : ℕ in atTop,(dyadicStepWidth T n:ℝ)<δ :=
    (actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmesh
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨q,hqT,hlo,hhi,hsum⟩ := actual_stopped_dyadic_increment_endpoint G T τ n
  rw [hsum]
  have hd : dist q (boundedStopClock τ T)≤(dyadicStepWidth T n:ℝ) := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo))]
    have H : (q:ℝ)≤(boundedStopClock τ T:ℝ)+(dyadicStepWidth T n:ℝ) := by
      exact_mod_cast hhi
    linarith
  have H := hcost q ⟨zero_le,hqT⟩ (boundedStopClock τ T)
    ⟨zero_le,boundedStopClock_le τ T⟩ (hd.trans_lt (hN n hn))
  have he : (G q-G 0)-(G (boundedStopClock τ T)-G 0)=G q-G (boundedStopClock τ T) := by ring
  rw [Real.dist_eq,he]
  simpa only [Real.dist_eq] using H

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
