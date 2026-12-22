module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawFiniteSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps

/-! Canonical actual stopped dyadic sums and their L2 classes. The raw
sum uses the stopping indicator directly; no arbitrary factor is part of
the definition. Tau may be infinite. No stopped convergence is asserted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def actualStoppedDyadicSum (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ) : C(ℝ≥0, ℝ) → ℝ :=
  actualStoppedFiniteSum
    (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n) τ (fun i => h (dyadicLeft T n i))

private theorem actualStoppedDyadicSum_memLp_two (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    MemLp (actualStoppedDyadicSum T n τ h) 2 pathLaw :=
  (actualStoppedFiniteSum_moments
    (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n) (actual_dyadic_grid_order T n)
    τ hτ (fun i => h (dyadicLeft T n i)) (fun i => hh _) (fun i => hH _)).1

private theorem actualStoppedDyadicSum_mean (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ), actualStoppedDyadicSum T n τ h w ∂pathLaw) = 0 :=
  (actualStoppedFiniteSum_moments
    (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n) (actual_dyadic_grid_order T n)
    τ hτ (fun i => h (dyadicLeft T n i)) (fun i => hh _) (fun i => hH _)).2.1

private def actualStoppedDyadicStepLp (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    Lp ℝ 2 pathLaw :=
  (actualStoppedDyadicSum_memLp_two T n τ hτ h hh hH).toLp (actualStoppedDyadicSum T n τ h)

private theorem actualStoppedDyadicStepLp_ae (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    (fun w : C(ℝ≥0, ℝ) => actualStoppedDyadicStepLp T n τ hτ h hh hH w) =ᵐ[pathLaw]
      actualStoppedDyadicSum T n τ h :=
  MemLp.coeFn_toLp _

private theorem actualStoppedDyadicStepLp_mean (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ), actualStoppedDyadicStepLp T n τ hτ h hh hH w ∂pathLaw) = 0 := by
  rw [integral_congr_ae (actualStoppedDyadicStepLp_ae T n τ hτ h hh hH)]
  exact actualStoppedDyadicSum_mean T n τ hτ h hh hH

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
