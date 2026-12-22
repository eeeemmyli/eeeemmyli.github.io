module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.BlockTelescoping
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Exact actual block flattening. The finite product equivalence implements
the quotient/remainder coarse-cell index; no refinement identity is assumed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section

private theorem actual_flat_block_refinement
    (m k : ℕ) (v : ℝ≥0) (A : Fin m → C(ℝ≥0, ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    (∑ a : Fin (m*k), A (finProdFinEquiv.symm a).1 w *
      (w (((a.val+1 : ℕ) : ℝ≥0)*v) - w ((a.val : ℝ≥0)*v))) =
    ∑ i : Fin m, A i w *
      (w (((i.val+1 : ℕ) : ℝ≥0)*((k : ℝ≥0)*v)) - w ((i.val : ℝ≥0)*((k : ℝ≥0)*v))) := by
  classical
  calc
    _ = ∑ p : Fin m × Fin k, A p.1 w *
        (w ((((p.2.val + k*p.1.val)+1 : ℕ) : ℝ≥0)*v) -
          w (((p.2.val + k*p.1.val : ℕ) : ℝ≥0)*v)) := by
      symm
      apply Fintype.sum_equiv finProdFinEquiv
      intro p
      simp only [Equiv.symm_apply_apply]
      rfl
    _ = ∑ i : Fin m, ∑ j : Fin k, A i w *
        (w ((((j.val + k*i.val)+1 : ℕ) : ℝ≥0)*v) -
          w (((j.val + k*i.val : ℕ) : ℝ≥0)*v)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin m, ∑ j : Fin k, A i w *
        (w ((i.val : ℝ≥0)*(k : ℝ≥0)*v + ((j.val+1 : ℕ) : ℝ≥0)*v) -
          w ((i.val : ℝ≥0)*(k : ℝ≥0)*v + (j.val : ℝ≥0)*v)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have h1 : (((j.val+k*i.val)+1 : ℕ) : ℝ≥0)*v =
          (i.val : ℝ≥0)*(k : ℝ≥0)*v + ((j.val+1 : ℕ) : ℝ≥0)*v := by
        push_cast
        ring
      have h0 : ((j.val+k*i.val : ℕ) : ℝ≥0)*v =
          (i.val : ℝ≥0)*(k : ℝ≥0)*v + (j.val : ℝ≥0)*v := by
        push_cast
        ring
      rw [h1,h0]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let F : ℕ → ℝ := fun a => A i w *
        (w ((i.val : ℝ≥0)*(k : ℝ≥0)*v + ((a+1 : ℕ) : ℝ≥0)*v) -
          w ((i.val : ℝ≥0)*(k : ℝ≥0)*v + (a : ℝ≥0)*v))
      change (∑ j : Fin k, F j.val) = _
      rw [Fin.sum_univ_eq_sum_range]
      change (∑ j ∈ Finset.range k, A i w *
        (w ((i.val : ℝ≥0)*(k : ℝ≥0)*v + ((j+1 : ℕ) : ℝ≥0)*v) -
          w ((i.val : ℝ≥0)*(k : ℝ≥0)*v + (j : ℝ≥0)*v))) = _
      rw [actual_uniform_weighted_block_refinement]
      congr 1
      have he : (i.val : ℝ≥0)*(k : ℝ≥0)*v + (k : ℝ≥0)*v =
          ((i.val+1 : ℕ) : ℝ≥0)*((k : ℝ≥0)*v) := by
        push_cast
        ring
      rw [he]
      congr 1
      ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
