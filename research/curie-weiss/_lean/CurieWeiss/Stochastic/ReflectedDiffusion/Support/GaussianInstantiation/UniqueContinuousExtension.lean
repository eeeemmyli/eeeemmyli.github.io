module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.ContinuousDyadicLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicDensity
import Mathlib.Topology.ContinuousMap.Basic

/-!
Private actual unique continuous-extension existence. All hypotheses are
the already established literal dyadic consistency/control facts. This
module does not choose a canonical path, introduce a sample carrier or
define a new probability law.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem continuous_extension_existsUnique (x : ℕ → ℝ)
    (hdup : ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j)
    (hctrl : ∀ T : ℕ, ∀ᶠ n in atTop, ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n) :
    ∃! f : C(ℝ≥0, ℝ), ∀ i : ℕ, f (dyadicTime i) = x i := by
  obtain ⟨f, hf, htail, _huniform⟩ := floorApproximants_uniform_limit x hdup hctrl
  have hc : Continuous f := continuous_of_floorApproximant_tails x f htail hctrl
  have hagree : ∀ i : ℕ, f (dyadicTime i) = x i :=
    floorApproximant_limit_agrees x f hdup hf
  refine ⟨⟨f, hc⟩, hagree, ?_⟩
  intro g hg
  have heq : (g : ℝ≥0 → ℝ) = f :=
    continuous_dyadic_extension_unique (g : ℝ≥0 → ℝ) f g.continuous hc
      (fun i : ℕ => (hg i).trans (hagree i).symm)
  apply ContinuousMap.ext
  intro s
  exact congrFun heq s

private theorem actual_unique_continuous_extension_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime,
      ∃! f : C(ℝ≥0, ℝ), ∀ i : ℕ, f (dyadicTime i) = x i := by
  filter_upwards [actual_dyadic_duplicate_consistency, actual_all_horizons_dyadic_control_ae]
    with x hdup hctrl
  exact continuous_extension_existsUnique x hdup hctrl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
