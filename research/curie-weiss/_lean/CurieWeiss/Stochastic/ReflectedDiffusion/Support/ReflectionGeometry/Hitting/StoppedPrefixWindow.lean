module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedPrefixTelescoping
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.BoundedClock

/-! Pure exact active-prefix geometry: the telescope endpoint overshoots the
true bounded stopping clock by at most one cell. Degenerate zero mesh and
infinite stopping times are allowed. -/
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem stopped_uniform_grid_prefix_window (u : ℝ≥0) (τ : ℝ≥0∞)
    (N m : ℕ) (hm : m≤N)
    (hprefix : ∀ k<N, (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ ↔ k<m) :
    boundedStopClock τ ((N:ℝ≥0)*u)≤(m:ℝ≥0)*u ∧
      (m:ℝ≥0)*u≤boundedStopClock τ ((N:ℝ≥0)*u)+u := by
  have hup : boundedStopClock τ ((N:ℝ≥0)*u)≤(m:ℝ≥0)*u := by
    by_cases hmN : m=N
    · subst m
      exact boundedStopClock_le _ _
    · have hmLt : m<N := by omega
      have hnot : ¬(((m:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ := by
        rw [hprefix m hmLt]
        exact Nat.lt_irrefl m
      have hτ : τ≤(((m:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) := le_of_not_gt hnot
      have H : min ((((N:ℝ≥0)*u):ℝ≥0∞)) τ≤(((m:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) :=
        (min_le_right _ _).trans hτ
      have H' : ((boundedStopClock τ ((N:ℝ≥0)*u)):ℝ≥0∞)≤(((m:ℝ≥0)*u):ℝ≥0∞) :=
        (boundedStopClock_coe τ ((N:ℝ≥0)*u)).trans_le H
      exact_mod_cast H'
  refine ⟨hup,?_⟩
  by_cases hm0 : m=0
  · subst m
    simp only [Nat.cast_zero,zero_mul]
    exact zero_le
  · have hq : m-1<m := by omega
    have hqN : m-1<N := by omega
    have hactive : ((((m-1:ℕ):ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ :=
      (hprefix (m-1) hqN).mpr hq
    have hleftT : ((m-1:ℕ):ℝ≥0)*u≤(N:ℝ≥0)*u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show m-1≤N by omega)) zero_le
    have H : ((((m-1:ℕ):ℝ≥0)*u : ℝ≥0):ℝ≥0∞)≤
        min ((((N:ℝ≥0)*u):ℝ≥0∞)) τ :=
      le_min (by exact_mod_cast hleftT) hactive.le
    have H' : ((((m-1:ℕ):ℝ≥0)*u):ℝ≥0∞)≤((boundedStopClock τ ((N:ℝ≥0)*u)):ℝ≥0∞) :=
      H.trans_eq (boundedStopClock_coe τ ((N:ℝ≥0)*u)).symm
    have hlo : ((m-1:ℕ):ℝ≥0)*u≤boundedStopClock τ ((N:ℝ≥0)*u) := by
      exact_mod_cast H'
    have he : (m:ℝ≥0)*u=((m-1:ℕ):ℝ≥0)*u+u := by
      have hm' : m=(m-1)+1 := by omega
      conv_lhs => rw [hm']
      push_cast
      ring
    rw [he]
    simpa only [add_comm] using add_le_add_right hlo u

private theorem stopped_uniform_grid_endpoint (G : C(ℝ≥0,ℝ)) (u : ℝ≥0)
    (τ : ℝ≥0∞) (N : ℕ) :
    ∃ m≤N,
      (∑ k∈Finset.range N,
        if (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ
        then G (((k+1:ℕ):ℝ≥0)*u)-G ((k:ℝ≥0)*u) else 0)=G ((m:ℝ≥0)*u)-G 0 ∧
      boundedStopClock τ ((N:ℝ≥0)*u)≤(m:ℝ≥0)*u ∧
      (m:ℝ≥0)*u≤boundedStopClock τ ((N:ℝ≥0)*u)+u := by
  obtain ⟨m,hm,hprefix,hsum⟩ := stopped_uniform_grid_prefix G u τ N
  exact ⟨m,hm,hsum,stopped_uniform_grid_prefix_window u τ N m hm hprefix⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
