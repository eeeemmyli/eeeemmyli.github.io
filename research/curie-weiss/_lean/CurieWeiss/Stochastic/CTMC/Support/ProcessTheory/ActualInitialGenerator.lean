module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.InitialGeneratorLimit
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.GeneratorBirthDeath

/-! Unconditional actual initial generator candidate for every finite-state real test function.
Full physical Markov property is a separate, unproved assertion. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped Topology BigOperators
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem actual_initial_generator (p : Parameters) (i : State p) (f : State p → ℝ) :
    Tendsto (fun t : ℝ =>
      ((∫ ω : Sample p, f (stateAt p ω (Real.toNNReal t)) ∂sampleLaw p i)-f i)/t)
      (𝓝[>] (0:ℝ))
      (𝓝 ((if h : i.val < p.N then upwardRate p.N i.val (beta p) *
          (f ⟨i.val+1, by omega⟩-f i) else 0) +
        (if h : 0 < i.val then downwardRate p.N i.val (beta p) *
          (f ⟨i.val-1, by have := i.isLt; omega⟩-f i) else 0))) := by
  classical
  have hB : ∀ j : State p, |f j| ≤ ∑ k : State p, |f k| := by
    intro j
    exact Finset.single_le_sum (fun k hk => abs_nonneg (f k)) (Finset.mem_univ j)
  have h := actual_initial_generator_limit p i f (∑ k : State p, |f k|) hB
  rw [initial_generator_birth_death p i f] at h
  exact h

end
end CurieWeiss.Stochastic.CTMC
