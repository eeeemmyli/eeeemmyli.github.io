module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.StoppedLocalizationFinite
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StepLp

/-! Actual terminal L2 localization estimate from actual finite-sum isometry
and convergence of both constructed terminal L2 classes. No desired norm cost
is an input. Generic profile bounds must be discharged for the actual source. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_infinite_time_isStoppingTime :
    IsStoppingTime actualBrownianNatural (fun _ : C(ℝ≥0,ℝ) => (∞:ℝ≥0∞)) := by
  intro t
  change MeasurableSet[actualBrownianNatural t] {W : C(ℝ≥0,ℝ) | (∞:ℝ≥0∞)≤(t:ℝ≥0∞)}
  simp

set_option maxHeartbeats 1000000 in
private theorem actual_raw_localization_terminal_cost (T : ℝ≥0)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,Continuous (fun t : Icc 0 T => H t W))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C) :
    ‖actualRawStoppedIntegralLp T (fun _ => ∞) actual_infinite_time_isStoppingTime H hHN hcont C hC hbound-
      actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound‖^2≤
        C^2*(T:ℝ)*pathLaw.real {W : C(ℝ≥0,ℝ) | τ W≤(T:ℝ≥0∞)} := by
  let Sinf : ℕ → Lp ℝ 2 pathLaw := fun n =>
    actualRawStoppedDyadicStepLp T n (fun _ => ∞) actual_infinite_time_isStoppingTime H hHN C hbound
  let Sτ : ℕ → Lp ℝ 2 pathLaw := fun n => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound
  let Iinf : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T (fun _ => ∞)
    actual_infinite_time_isStoppingTime H hHN hcont C hC hbound
  let Iτ : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound
  have hinf : Tendsto Sinf atTop (𝓝 Iinf) :=
    (actualRawStoppedIntegralLp_characterization T (fun _ => ∞)
      actual_infinite_time_isStoppingTime H hHN hcont C hC hbound).1
  have hτL : Tendsto Sτ atTop (𝓝 Iτ) :=
    (actualRawStoppedIntegralLp_characterization T τ hτ H hHN hcont C hC hbound).1
  have hcost (n : ℕ) : ‖Sinf n-Sτ n‖^2≤
      C^2*(T:ℝ)*pathLaw.real {W : C(ℝ≥0,ℝ) | τ W≤(T:ℝ≥0∞)} := by
    dsimp only [Sinf,Sτ]
    unfold actualRawStoppedDyadicStepLp
    rw [←MemLp.toLp_sub,actual_toLp_norm_sq]
    exact (actual_raw_localization_finite_cost T n τ hτ H hHN C hC hbound).2
  have hNorm : Tendsto (fun n : ℕ => ‖Sinf n-Sτ n‖^2) atTop (𝓝 (‖Iinf-Iτ‖^2)) :=
    ((hinf.sub hτL).norm).pow 2
  exact le_of_tendsto hNorm (Filter.Eventually.of_forall hcost)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
