module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedDyadicTelescoping

/-! Literal strict occupancy and deterministic cutoff clock costs, including
infinite tau. The actual prefix endpoint supplies every lattice-count error;
there is no new floor/counting estimate or probability hypothesis. -/
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open StochasticIntegration
noncomputable section

private theorem generic_cutoff_clock_min (τ : ℝ≥0∞) (T s : ℝ≥0) :
    boundedStopClock (min τ (s:ℝ≥0∞)) T=min (boundedStopClock τ T) s := by
  apply ENNReal.coe_injective
  rw [boundedStopClock_coe,ENNReal.coe_min,boundedStopClock_coe]
  ac_rfl

private theorem generic_min_increment_bound (a s t : ℝ≥0) (hst : s≤t) :
    (min a t:ℝ)-(min a s:ℝ)≤(t:ℝ)-(s:ℝ) := by
  by_cases has : a≤s
  · have hat : (a:ℝ)≤(t:ℝ) := by exact_mod_cast has.trans hst
    have hasR : (a:ℝ)≤(s:ℝ) := by exact_mod_cast has
    rw [min_eq_left hat,min_eq_left hasR,sub_self]
    exact sub_nonneg.mpr (by exact_mod_cast hst)
  · have hsa : (s:ℝ)≤(a:ℝ) := by exact_mod_cast (le_of_not_ge has)
    rw [min_eq_right hsa]
    exact sub_le_sub_right (min_le_right (a:ℝ) (t:ℝ)) (s:ℝ)

private theorem generic_actual_strict_occupancy_endpoint (T : ℝ≥0) (τ : ℝ≥0∞) (n : ℕ) :
    ∃ q : ℝ≥0,q≤T ∧ boundedStopClock τ T≤q ∧ q≤boundedStopClock τ T+dyadicStepWidth T n ∧
      (∑ k : Fin (2^n),if ((dyadicLeft T n k).val:ℝ≥0∞)<τ then (dyadicStepWidth T n:ℝ) else 0)=(q:ℝ) := by
  let G : C(ℝ≥0,ℝ) := ⟨fun r => (r:ℝ),NNReal.continuous_coe⟩
  obtain ⟨q,hqT,hlo,hhi,hEq⟩ := actual_stopped_dyadic_increment_endpoint G T τ n
  refine ⟨q,hqT,hlo,hhi,?_⟩
  simpa only [G,ContinuousMap.coe_mk,NNReal.coe_add,add_sub_cancel_left,NNReal.coe_zero,sub_zero] using hEq

private theorem generic_cutoff_occupancy_difference_bound (T s t : ℝ≥0) (hst : s≤t)
    (τ : ℝ≥0∞) (n : ℕ) :
    (∑ k : Fin (2^n),if ((dyadicLeft T n k).val:ℝ≥0∞)<min τ (t:ℝ≥0∞) then (dyadicStepWidth T n:ℝ) else 0)-
    (∑ k : Fin (2^n),if ((dyadicLeft T n k).val:ℝ≥0∞)<min τ (s:ℝ≥0∞) then (dyadicStepWidth T n:ℝ) else 0)≤
      (t:ℝ)-(s:ℝ)+(dyadicStepWidth T n:ℝ) := by
  obtain ⟨qt,hqtT,hqtlo,hqthi,hqt⟩ := generic_actual_strict_occupancy_endpoint T (min τ (t:ℝ≥0∞)) n
  obtain ⟨qs,hqsT,hqslo,hqshi,hqs⟩ := generic_actual_strict_occupancy_endpoint T (min τ (s:ℝ≥0∞)) n
  rw [hqt,hqs]
  have ht : (qt:ℝ)≤(boundedStopClock (min τ (t:ℝ≥0∞)) T:ℝ)+(dyadicStepWidth T n:ℝ) := by exact_mod_cast hqthi
  have hs : (boundedStopClock (min τ (s:ℝ≥0∞)) T:ℝ)≤(qs:ℝ) := by exact_mod_cast hqslo
  rw [generic_cutoff_clock_min] at ht hs
  simp only [NNReal.coe_min] at ht hs
  have hmin := generic_min_increment_bound (boundedStopClock τ T) s t hst
  linarith [ht,hs,hmin]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
