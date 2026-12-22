module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.GoodEvent
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.UniqueContinuousExtension

/-!
Private ordinary bridge for every member of the literal good event. No
sample carrier, canonical path selection or stochastic law is defined.
The approximation assertions quantify over any continuous extension with
the required dyadic data; existence and uniqueness are proved separately.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem good_continuous_extension_existsUnique (x : ℕ → ℝ) (hx : x ∈ dyadicGood) :
    ∃! f : C(ℝ≥0, ℝ), ∀ i : ℕ, f (dyadicTime i) = x i := by
  exact continuous_extension_existsUnique x hx.1
    (fun T : ℕ => eventually_atTop.mpr (hx.2 T))

private theorem good_extension_floor_approximation (x : ℕ → ℝ) (hx : x ∈ dyadicGood)
    (f : C(ℝ≥0, ℝ)) (hf : ∀ i : ℕ, f (dyadicTime i) = x i) :
    (∀ s : ℝ≥0, Tendsto (fun n : ℕ => floorApproximant x s n) atTop (𝓝 (f s))) ∧
    (∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℝ≥0,
      (s : ℝ) ≤ (T : ℝ) → dist (floorApproximant x s n) (f s) ≤
        dyadicRadiusBase^n / (1 - dyadicRadiusBase)) ∧
    (∀ T : ℕ, TendstoUniformlyOn (fun n : ℕ => fun s : ℝ≥0 => floorApproximant x s n)
      (f : ℝ≥0 → ℝ) atTop (Icc 0 (T : ℝ≥0))) := by
  have hctrl : ∀ T : ℕ, ∀ᶠ n in atTop, ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n :=
    fun T : ℕ => eventually_atTop.mpr (hx.2 T)
  obtain ⟨g, hg, htail, huniform⟩ := floorApproximants_uniform_limit x hx.1 hctrl
  have hc : Continuous g := continuous_of_floorApproximant_tails x g htail hctrl
  have hagree : ∀ i : ℕ, g (dyadicTime i) = x i :=
    floorApproximant_limit_agrees x g hx.1 hg
  have heq : (f : ℝ≥0 → ℝ) = g :=
    continuous_dyadic_extension_unique (f : ℝ≥0 → ℝ) g f.continuous hc
      (fun i : ℕ => (hf i).trans (hagree i).symm)
  rw [← heq] at hg htail huniform
  exact ⟨hg, htail, huniform⟩

private theorem good_extension_floor_limit (x : ℕ → ℝ) (hx : x ∈ dyadicGood)
    (f : C(ℝ≥0, ℝ)) (hf : ∀ i : ℕ, f (dyadicTime i) = x i) (s : ℝ≥0) :
    Tendsto (fun n : ℕ => floorApproximant x s n) atTop (𝓝 (f s)) :=
  (good_extension_floor_approximation x hx f hf).1 s

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
