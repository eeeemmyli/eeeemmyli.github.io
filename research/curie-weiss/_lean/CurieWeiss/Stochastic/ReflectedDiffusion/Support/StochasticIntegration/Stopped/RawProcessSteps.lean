module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.DyadicSteps

/-! Literal raw-process stopped sums. Full-past factors are chosen only
inside proofs; no off-past version is part of any model definition. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actualRawProcess_factor (T : ℝ≥0)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t)) :
    ∃ h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ,
      (∀ t, Measurable (h t)) ∧
      ∀ t w, h t (fun q : Iic t.val => w q.val) = H t w := by
  have hf (t : Icc 0 T) : ∃ g : (Iic t.val → ℝ) → ℝ,
      Measurable g ∧ H t = g ∘ (fun w : C(ℝ≥0, ℝ) => fun q : Iic t.val => w q.val) := by
    have hm := hHN t
    rw [actualBrownianNatural_eq_comap] at hm
    exact hm.exists_eq_measurable_comp
  choose h hh he using hf
  exact ⟨h,hh,fun t w => (congrFun (he t) w).symm⟩

private theorem actualRawProcess_memLp (T : ℝ≥0)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      ∀ t : Icc 0 T, |H t w| ≤ C) (t : Icc 0 T) : MemLp (H t) 2 pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hm : Measurable (H t) := (hHN t).mono (actualBrownianNatural.le t.val) le_rfl
  apply MemLp.of_bound hm.aestronglyMeasurable C
  filter_upwards [hbound] with w hw
  simpa only [Real.norm_eq_abs] using hw t

private def actualRawStoppedDyadicSum (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ i : Fin (2^n), strictStoppedValue (dyadicLeft T n i).val (τ w)
    (H (dyadicLeft T n i) w) *
    (w ((dyadicLeft T n i).val + dyadicStepWidth T n) - w (dyadicLeft T n i).val)

private theorem actualRawStoppedDyadicSum_eq_factor (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (he : ∀ t w, h t (fun q : Iic t.val => w q.val) = H t w) :
    actualRawStoppedDyadicSum T n τ H = actualStoppedDyadicSum T n τ h := by
  funext w
  unfold actualRawStoppedDyadicSum actualStoppedDyadicSum actualStoppedFiniteSum
  apply Finset.sum_congr rfl
  intro i _
  change strictStoppedValue (dyadicLeft T n i).val (τ w) (H (dyadicLeft T n i) w) *
      (w ((dyadicLeft T n i).val + dyadicStepWidth T n) - w (dyadicLeft T n i).val) =
    strictStoppedValue (dyadicLeft T n i).val (τ w)
      (h (dyadicLeft T n i) (fun q : Iic (dyadicLeft T n i).val => w q.val)) *
      (w ((dyadicLeft T n i).val + dyadicStepWidth T n) - w (dyadicLeft T n i).val)
  rw [he]

private theorem actualRawStoppedDyadicSum_memLp (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      ∀ t : Icc 0 T, |H t w| ≤ C) :
    MemLp (actualRawStoppedDyadicSum T n τ H) 2 pathLaw := by
  obtain ⟨h,hh,he⟩ := actualRawProcess_factor T H hHN
  have hHL2 (t : Icc 0 T) : MemLp (fun w : C(ℝ≥0, ℝ) =>
      h t (fun q : Iic t.val => w q.val)) 2 pathLaw := by
    have heq : (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) = H t := funext (he t)
    rw [heq]
    exact actualRawProcess_memLp T H hHN C hbound t
  rw [actualRawStoppedDyadicSum_eq_factor T n τ H h he]
  exact actualStoppedDyadicSum_memLp_two T n τ hτ h hh hHL2

private def actualRawStoppedDyadicStepLp (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      ∀ t : Icc 0 T, |H t w| ≤ C) : Lp ℝ 2 pathLaw :=
  (actualRawStoppedDyadicSum_memLp T n τ hτ H hHN C hbound).toLp (actualRawStoppedDyadicSum T n τ H)

private theorem actualRawStoppedDyadicStepLp_ae (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      ∀ t : Icc 0 T, |H t w| ≤ C) :
    (fun w : C(ℝ≥0, ℝ) => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound w) =ᵐ[pathLaw]
      actualRawStoppedDyadicSum T n τ H := MemLp.coeFn_toLp _

private theorem actualRawStoppedDyadicStepLp_eq_factor (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      ∀ t : Icc 0 T, |H t w| ≤ C)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ) (hh : ∀ t, Measurable (h t))
    (hHL2 : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (he : ∀ t w, h t (fun q : Iic t.val => w q.val) = H t w) :
    actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound =
      actualStoppedDyadicStepLp T n τ hτ h hh hHL2 := by
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall
    (congrFun (actualRawStoppedDyadicSum_eq_factor T n τ H h he)))

private theorem actualRawStoppedDyadicStepLp_mean_zero (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hHN : ∀ t, Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw,
      ∀ t : Icc 0 T, |H t w| ≤ C) :
    (∫ w : C(ℝ≥0, ℝ),
      (((actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound : Lp ℝ 2 pathLaw) :
        C(ℝ≥0, ℝ) → ℝ) w : ℝ) ∂pathLaw) = 0 := by
  obtain ⟨h,hh,he⟩ := actualRawProcess_factor T H hHN
  have hHL2 (t : Icc 0 T) : MemLp (fun w : C(ℝ≥0, ℝ) =>
      h t (fun q : Iic t.val => w q.val)) 2 pathLaw := by
    have heq : (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) = H t := funext (he t)
    rw [heq]
    exact actualRawProcess_memLp T H hHN C hbound t
  have hLp : actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound =
      actualStoppedDyadicStepLp T n τ hτ h hh hHL2 :=
    actualRawStoppedDyadicStepLp_eq_factor T n τ hτ H hHN C hbound h hh hHL2 he
  have hIntegral : (fun w : C(ℝ≥0, ℝ) =>
      actualRawStoppedDyadicStepLp T n τ hτ H hHN C hbound w) =
      (fun w : C(ℝ≥0, ℝ) => actualStoppedDyadicStepLp T n τ hτ h hh hHL2 w) :=
    congrArg (fun Z : Lp ℝ 2 pathLaw => fun w : C(ℝ≥0, ℝ) => Z w) hLp
  rw [hIntegral]
  exact actualStoppedDyadicStepLp_mean T n τ hτ h hh hHL2

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
