module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.FlatBlockRefinement
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StrictStoppedCoefficient
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open StochasticIntegration
noncomputable section

/-! The flat block identity is instantiated at ONE fixed sample omega.
The auxiliary A ignores its path argument and captures omega. This is pure
pointwise algebra, not coefficient factorization through the Brownian path. -/
private theorem generic_integer_refinement_difference_identity
    {Ω : Type*} (W : Ω → C(ℝ≥0,ℝ)) (M m : ℕ) (u : ℝ≥0)
    (τ : Ω → ℝ≥0∞) (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∑ a : Fin (M*m),strictStoppedValue ((a.val:ℝ≥0)*u) (τ ω) (H ((a.val:ℝ≥0)*u) ω)*
      (W ω ((a.val:ℝ≥0)*u+u)-W ω ((a.val:ℝ≥0)*u)))-
    (∑ j : Fin M,strictStoppedValue ((j.val:ℝ≥0)*((m:ℝ≥0)*u)) (τ ω)
      (H ((j.val:ℝ≥0)*((m:ℝ≥0)*u)) ω)*
      (W ω ((j.val:ℝ≥0)*((m:ℝ≥0)*u)+(m:ℝ≥0)*u)-W ω ((j.val:ℝ≥0)*((m:ℝ≥0)*u))))=
    (∑ a : Fin (M*m),(strictStoppedValue ((a.val:ℝ≥0)*u) (τ ω) (H ((a.val:ℝ≥0)*u) ω)-
      strictStoppedValue (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)) (τ ω)
        (H (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)) ω))*
      (W ω ((a.val:ℝ≥0)*u+u)-W ω ((a.val:ℝ≥0)*u))) := by
  let A (j : Fin M) (_ : C(ℝ≥0,ℝ)) : ℝ := strictStoppedValue
    ((j.val:ℝ≥0)*((m:ℝ≥0)*u)) (τ ω) (H ((j.val:ℝ≥0)*((m:ℝ≥0)*u)) ω)
  have hFlat := actual_flat_block_refinement M m u A (W ω)
  have hEnd (k : ℕ) (v : ℝ≥0) : ((k+1:ℕ):ℝ≥0)*v=(k:ℝ≥0)*v+v := by push_cast;ring
  simp_rw [hEnd] at hFlat
  rw [←hFlat]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [A]
  ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
