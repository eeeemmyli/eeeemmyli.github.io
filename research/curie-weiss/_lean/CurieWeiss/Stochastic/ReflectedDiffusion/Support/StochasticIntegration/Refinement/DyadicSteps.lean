module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StepLp

/-! The actual dyadic adapted Brownian sums. The zero horizon is allowed;
no convergence/refinement assertion is introduced as an input. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def dyadicStepWidth (T : ℝ≥0) (n : ℕ) : ℝ≥0 := T / ((2 : ℝ≥0)^n)

private theorem dyadicStepWidth_nonzero_denominator (n : ℕ) : (2 : ℝ≥0)^n ≠ 0 := by
  positivity

private theorem dyadicLeft_le (T : ℝ≥0) (n : ℕ) (i : Fin (2^n)) :
    (i.val : ℝ≥0)*dyadicStepWidth T n ≤ T := by
  have hi : (i.val : ℝ≥0) ≤ (2 : ℝ≥0)^n := by
    exact_mod_cast (Nat.le_of_lt i.isLt)
  calc
    _ ≤ (2 : ℝ≥0)^n * dyadicStepWidth T n :=
      mul_le_mul_of_nonneg_right hi zero_le
    _ = T := by
      unfold dyadicStepWidth
      rw [mul_comm, div_mul_cancel₀ _ (dyadicStepWidth_nonzero_denominator n)]

private def dyadicLeft (T : ℝ≥0) (n : ℕ) (i : Fin (2^n)) : Icc 0 T :=
  ⟨(i.val : ℝ≥0)*dyadicStepWidth T n, zero_le, dyadicLeft_le T n i⟩

private theorem actual_dyadic_grid_order (T : ℝ≥0) (n : ℕ)
    (i j : Fin (2^n)) (hij : i < j) :
    (dyadicLeft T n i).val + dyadicStepWidth T n ≤ (dyadicLeft T n j).val := by
  have hi : ((i.val + 1 : ℕ) : ℝ≥0) ≤ (j.val : ℝ≥0) := by
    exact_mod_cast (Nat.succ_le_of_lt hij)
  change (i.val : ℝ≥0)*dyadicStepWidth T n + dyadicStepWidth T n ≤
    (j.val : ℝ≥0)*dyadicStepWidth T n
  calc
    _ = ((i.val + 1 : ℕ) : ℝ≥0)*dyadicStepWidth T n := by
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi zero_le

private def actualDyadicStepLp (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun r : Iic t.val => w r.val)) 2 pathLaw) :
    Lp ℝ 2 pathLaw :=
  actualStepLp (fun i : Fin (2^n) => (dyadicLeft T n i).val)
    (fun _ : Fin (2^n) => dyadicStepWidth T n)
    (actual_dyadic_grid_order T n)
    (fun i => h (dyadicLeft T n i)) (fun i => hh (dyadicLeft T n i))
    (fun i => hH (dyadicLeft T n i))

private theorem actualDyadicStepLp_ae (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun r : Iic t.val => w r.val)) 2 pathLaw) :
    (fun w : C(ℝ≥0, ℝ) => actualDyadicStepLp T n h hh hH w) =ᵐ[pathLaw]
      (fun w : C(ℝ≥0, ℝ) => ∑ i : Fin (2^n),
        h (dyadicLeft T n i) (fun r : Iic (dyadicLeft T n i).val => w r.val) *
          (w ((dyadicLeft T n i).val + dyadicStepWidth T n) - w (dyadicLeft T n i).val)) :=
  actualStepLp_ae _ _ _ _ _ _

private theorem actualDyadicStepLp_mean (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun r : Iic t.val => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ), actualDyadicStepLp T n h hh hH w ∂pathLaw) = 0 :=
  actualStepLp_mean _ _ _ _ _ _

private theorem actualDyadicStepLp_norm_sq (T : ℝ≥0) (n : ℕ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun r : Iic t.val => w r.val)) 2 pathLaw) :
    ‖actualDyadicStepLp T n h hh hH‖^2 =
      (dyadicStepWidth T n : ℝ) * ∑ i : Fin (2^n),
        ∫ w : C(ℝ≥0, ℝ), h (dyadicLeft T n i)
          (fun r : Iic (dyadicLeft T n i).val => w r.val)^2 ∂pathLaw := by
  unfold actualDyadicStepLp
  rw [actualStepLp_norm_sq, Finset.mul_sum]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
