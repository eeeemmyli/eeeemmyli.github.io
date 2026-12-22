module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.MeanSquareContinuity
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_bounded_integrand_uniform_mean_square
    (T : ℝ≥0) (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hH : ∀ t, Measurable (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Icc 0 T,
      dist s t < δ → (∫ w : C(ℝ≥0, ℝ), (H s w - H t w)^2 ∂pathLaw) < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (actual_bounded_integrand_joint_mean_square_continuous T H hH hcont C hC hbound)
  intro ε hε
  obtain ⟨δ,hδ,hδbound⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t hst
  have hd : dist ((s,t) : Icc 0 T × Icc 0 T) (s,s) < δ := by
    simpa only [dist_prod_same_left, dist_comm] using hst
  have he := hδbound hd
  change dist (∫ w : C(ℝ≥0, ℝ), (H s w - H t w)^2 ∂pathLaw)
    (∫ w : C(ℝ≥0, ℝ), (H s w - H s w)^2 ∂pathLaw) < ε at he
  rw [actual_bounded_integrand_mean_square_diagonal, Real.dist_eq, sub_zero] at he
  exact (le_abs_self _).trans_lt he

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
