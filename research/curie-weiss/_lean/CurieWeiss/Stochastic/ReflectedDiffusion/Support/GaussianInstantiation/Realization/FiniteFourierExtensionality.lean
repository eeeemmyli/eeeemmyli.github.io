module

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
Private finite-dimensional Fourier extensionality in the ordinary Pi
sup-norm space. The premise concerns every coefficient vector, not scalar
marginals. No product-measure factorization or coordinate independence is
used. This generic implication is not a Brownian existence assumption.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
noncomputable section

private theorem finite_fourier_extensionality {I : Type*} [Fintype I]
    (μ ν : Measure (I → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ θ : I → ℝ,
      (∫ v : I → ℝ, Complex.exp (((∑ i : I, θ i * v i) : ℝ) * Complex.I) ∂μ) =
      (∫ v : I → ℝ, Complex.exp (((∑ i : I, θ i * v i) : ℝ) * Complex.I) ∂ν)) :
    μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  let θ : I → ℝ := fun i => L (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i 1)
  have hsum : ∀ v : I → ℝ, (∑ i : I, θ i * v i) = L v := by
    intro v
    calc
      _ = ∑ i : I, (L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i)) (v i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        symm
        calc
          _ = v i * θ i := by
            simpa [θ, smul_eq_mul] using
              (L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i)).map_smul (v i) (1 : ℝ)
          _ = θ i * v i := mul_comm _ _
      _ = L v := ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := fun _ : I => ℝ) L v
  rw [charFunDual_apply, charFunDual_apply]
  simpa only [hsum] using h θ

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
