module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps

/-! Pure pathwise strict-stop prefix telescoping. The active indices are
PRODUCED from monotonicity of the actual strict stopping indicator.
No stochastic or optional-stopping premise occurs. -/
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem decreasing_predicate_prefix (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k l : ℕ,k≤l → P l → P k) (N : ℕ) :
    ∃ m≤N, ∀ k<N,P k ↔ k<m := by
  induction N with
  | zero => exact ⟨0,le_rfl,by intro k hk; omega⟩
  | succ N ih =>
    by_cases hN : P N
    · refine ⟨N+1,le_rfl,?_⟩
      intro k hk
      exact ⟨fun _ => hk,fun _ => hP k N (by omega) hN⟩
    · obtain ⟨m,hm,hmp⟩ := ih
      refine ⟨m,by omega,?_⟩
      intro k hk
      by_cases hkN : k<N
      · exact hmp k hkN
      · have he : k=N := by omega
        subst k
        simp only [hN,false_iff]
        omega

private theorem finite_prefix_telescoping (F : ℕ → ℝ) (N m : ℕ) (hm : m≤N) :
    (∑ k∈Finset.range N,if k<m then F (k+1)-F k else 0)=F m-F 0 := by
  have he : (Finset.range N).filter (fun k => k<m)=Finset.range m := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← Finset.sum_filter,he]
  exact Finset.sum_range_sub F m

private theorem stopped_uniform_grid_prefix (G : C(ℝ≥0,ℝ)) (u : ℝ≥0)
    (τ : ℝ≥0∞) (N : ℕ) :
    ∃ m≤N,
      (∀ k<N, (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ ↔ k<m) ∧
      (∑ k∈Finset.range N,
        if (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ
        then G (((k+1:ℕ):ℝ≥0)*u)-G ((k:ℝ≥0)*u) else 0)=G ((m:ℝ≥0)*u)-G 0 := by
  have hP : ∀ k l : ℕ,k≤l →
      (((l:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ → (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ := by
    intro k l hkl hl
    have H : (k:ℝ≥0)*u≤(l:ℝ≥0)*u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) zero_le
    have H' : (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)≤(((l:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) := by
      exact_mod_cast H
    exact H'.trans_lt hl
  obtain ⟨m,hm,hmp⟩ := decreasing_predicate_prefix
    (fun k => (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ) hP N
  refine ⟨m,hm,hmp,?_⟩
  calc
    _ = ∑ k∈Finset.range N,
        if k<m then G (((k+1:ℕ):ℝ≥0)*u)-G ((k:ℝ≥0)*u) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [hmp k (Finset.mem_range.mp hk)]
    _ = _ := by
      simpa only [Nat.cast_zero,zero_mul] using
        finite_prefix_telescoping (fun k => G ((k:ℝ≥0)*u)) N m hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
