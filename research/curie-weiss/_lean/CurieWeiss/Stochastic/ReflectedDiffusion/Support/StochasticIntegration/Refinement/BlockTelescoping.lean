module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianFiniteSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact pathwise refinement of actual Brownian increment blocks. These
identities do not assert that a stochastic integral limit exists. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section

private theorem actual_uniform_increment_telescoping
    (w : C(ℝ≥0, ℝ)) (s u : ℝ≥0) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      (w (s + ((k+1 : ℕ) : ℝ≥0)*u) - w (s + (k : ℝ≥0)*u))) =
      w (s + (n : ℝ≥0)*u) - w s := by
  simpa only [Nat.cast_zero, zero_mul, add_zero] using
    (Finset.sum_range_sub (fun k : ℕ => w (s + (k : ℝ≥0)*u)) n)

private theorem actual_uniform_weighted_block_refinement
    (w : C(ℝ≥0, ℝ)) (s u : ℝ≥0) (n : ℕ) (a : ℝ) :
    (∑ k ∈ Finset.range n,
      a*(w (s + ((k+1 : ℕ) : ℝ≥0)*u) - w (s + (k : ℝ≥0)*u))) =
      a*(w (s + (n : ℝ≥0)*u) - w s) := by
  rw [← Finset.mul_sum, actual_uniform_increment_telescoping]

private theorem actual_finite_block_refinement
    {ι : Type*} [Fintype ι]
    (s u : ι → ℝ≥0) (n : ℕ)
    (A : ι → C(ℝ≥0, ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    (∑ i : ι, ∑ k ∈ Finset.range n,
      A i w*(w (s i + ((k+1 : ℕ) : ℝ≥0)*u i) - w (s i + (k : ℝ≥0)*u i))) =
      ∑ i : ι, A i w*(w (s i + (n : ℝ≥0)*u i) - w (s i)) := by
  apply Finset.sum_congr rfl
  intro i _
  exact actual_uniform_weighted_block_refinement w (s i) (u i) n (A i w)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
