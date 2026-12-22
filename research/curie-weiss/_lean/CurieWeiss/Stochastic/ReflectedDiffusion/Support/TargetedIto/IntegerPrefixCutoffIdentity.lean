module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StrictStoppedCoefficient
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open StochasticIntegration
noncomputable section

/-! Exact aligned deterministic cutoff on arbitrary finite uniform grids.
This supports every k*T/2^r prefix, not only k=1. Strict equality at the
prefix endpoint is explicitly excluded; no floor or probabilistic premise. -/
private theorem generic_integer_prefix_cutoff_identity
    (N L : ℕ) (hLN : L≤N) (u : ℝ≥0) (hu : 0<u) (τ : ℝ≥0∞)
    (H : ℝ≥0 → ℝ) (W : C(ℝ≥0,ℝ)) :
    (∑ k : Fin N,strictStoppedValue ((k.val:ℝ≥0)*u) (min τ (((L:ℝ≥0)*u : ℝ≥0):ℝ≥0∞))
      (H ((k.val:ℝ≥0)*u))*(W ((k.val:ℝ≥0)*u+u)-W ((k.val:ℝ≥0)*u)))=
    (∑ k : Fin L,strictStoppedValue ((k.val:ℝ≥0)*u) τ
      (H ((k.val:ℝ≥0)*u))*(W ((k.val:ℝ≥0)*u+u)-W ((k.val:ℝ≥0)*u))) := by
  let f (k : ℕ) : ℝ := strictStoppedValue ((k:ℝ≥0)*u) (min τ (((L:ℝ≥0)*u : ℝ≥0):ℝ≥0∞))
    (H ((k:ℝ≥0)*u))*(W ((k:ℝ≥0)*u+u)-W ((k:ℝ≥0)*u))
  let g (k : ℕ) : ℝ := strictStoppedValue ((k:ℝ≥0)*u) τ
    (H ((k:ℝ≥0)*u))*(W ((k:ℝ≥0)*u+u)-W ((k:ℝ≥0)*u))
  have hinside (k : ℕ) (hk : k<L) : f k=g k := by
    have hlt : (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<(((L:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) := by
      exact_mod_cast mul_lt_mul_of_pos_right (show (k:ℝ≥0)<(L:ℝ≥0) by exact_mod_cast hk) hu
    dsimp only [f,g,strictStoppedValue]
    simp only [lt_min_iff,hlt,and_true]
  have houtside (k : ℕ) (hk : L≤k) : f k=0 := by
    have hle : (((L:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)≤(((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) := by
      exact_mod_cast mul_le_mul_of_nonneg_right (show (L:ℝ≥0)≤(k:ℝ≥0) by exact_mod_cast hk) zero_le
    have hn : ¬(((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<min τ (((L:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) :=
      fun H => (not_lt_of_ge hle) (H.trans_le (min_le_right _ _))
    simp only [f,strictStoppedValue,if_neg hn,zero_mul]
  change (∑ k : Fin N,f k.val)=(∑ k : Fin L,g k.val)
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  symm
  calc
    _ = ∑ k∈Finset.range L,f k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (hinside k (Finset.mem_range.mp hk)).symm
    _ = _ := Finset.sum_subset (Finset.range_mono hLN) (by
      intro k hkN hkL
      exact houtside k (Nat.le_of_not_gt (fun H => hkL (Finset.mem_range.mpr H))))

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
