module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessSteps
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.Cauchy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.L2Expectation

/-! The actual RAW adapted-process terminal stopped integral. The model
never chooses an off-past factor. The canonical limit is selected only
after unique L2-class existence is proved. Tau may be infinite. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_raw_stopped_steps_cauchy (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    CauchySeq (fun n : ℕ => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound) := by
  obtain ⟨h,hh,he⟩ := actualRawProcess_factor T H hHN
  have hHL2 (t : Icc 0 T) : MemLp (fun w : C(ℝ≥0, ℝ) =>
      h t (fun q : Iic t.val => w q.val)) 2 pathLaw := by
    have heq : (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) = H t := funext (he t)
    rw [heq]
    exact actualRawProcess_memLp T H hHN C hbound t
  have hc : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      Continuous (fun t : Icc 0 T => h t (fun q : Iic t.val => w q.val)) := by
    filter_upwards [hcont] with w hw
    have heq : (fun t : Icc 0 T => h t (fun q : Iic t.val => w q.val)) =
        (fun t : Icc 0 T => H t w) := funext (fun t => he t w)
    rw [heq]
    exact hw
  have hb : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T,
      |h t (fun q : Iic t.val => w q.val)| ≤ C := by
    filter_upwards [hbound] with w hw
    intro t
    rw [he t w]
    exact hw t
  have hs : (fun n : ℕ => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound) =
      (fun n : ℕ => actualStoppedDyadicStepLp T n τ hτ h hh hHL2) :=
    funext (fun n => actualRawStoppedDyadicStepLp_eq_factor T n τ hτ H hHN C hbound h hh hHL2 he)
  rw [hs]
  exact actual_stopped_dyadic_steps_cauchy T τ hτ h hh hHL2 hc C hC hb

private theorem actual_raw_stopped_limit_existsUnique (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    ∃! Z : Lp ℝ 2 pathLaw,
      Tendsto (fun n : ℕ => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound) atTop (𝓝 Z) := by
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete
    (actual_raw_stopped_steps_cauchy T τ hτ H hHN hcont C hC hbound)
  exact ⟨Z,hZ,fun Y hY => tendsto_nhds_unique hY hZ⟩

private def actualRawStoppedIntegralLp (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) : Lp ℝ 2 pathLaw :=
  Classical.choose (actual_raw_stopped_limit_existsUnique T τ hτ H hHN hcont C hC hbound)

private theorem actualRawStoppedIntegralLp_characterization (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    let S : ℕ → Lp ℝ 2 pathLaw :=
      (fun n : ℕ => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound);
    let Z₀ : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound;
    Tendsto S atTop (𝓝 Z₀) ∧
      ∀ Z : Lp ℝ 2 pathLaw, Tendsto S atTop (𝓝 Z) ↔ Z = Z₀ := by
  dsimp only
  have he := Classical.choose_spec
    (actual_raw_stopped_limit_existsUnique T τ hτ H hHN hcont C hC hbound)
  refine ⟨he.1,fun Z => ⟨fun hZ => he.2 Z hZ,?_⟩⟩
  rintro rfl
  exact he.1

private theorem actualRawStoppedIntegralLp_integrable (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    Integrable (fun w : C(ℝ≥0, ℝ) =>
      (((actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound : Lp ℝ 2 pathLaw) :
        C(ℝ≥0, ℝ) → ℝ) w : ℝ)) pathLaw :=
  actual_L2_integrable (actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound)

private theorem actualRawStoppedIntegralLp_mean_zero (T : ℝ≥0)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    (∫ w : C(ℝ≥0, ℝ),
      (((actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound : Lp ℝ 2 pathLaw) :
        C(ℝ≥0, ℝ) → ℝ) w : ℝ) ∂pathLaw) = 0 := by
  have ht := actual_L2_expectation_continuous.continuousAt.tendsto.comp
    (actualRawStoppedIntegralLp_characterization T τ hτ H hHN hcont C hC hbound).1
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 (∫ w : C(ℝ≥0, ℝ), actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound w ∂pathLaw)) := by
    simpa only [Function.comp_def,actualRawStoppedDyadicStepLp_mean_zero] using ht
  exact tendsto_nhds_unique hz tendsto_const_nhds

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
