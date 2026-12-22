module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessSteps
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.NoiseQuadraticVariation

/-! Literal raw bounded adapted strict-stopped centered-square sums. Past
factors exist ONLY inside proofs. No coefficient continuity is required. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation GaussianInstantiation.Realization
noncomputable section

private def actualRawStoppedDyadicQVSum (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (w : C(ℝ≥0,ℝ)) : ℝ :=
  ∑ i : Fin (2^n),strictStoppedValue (dyadicLeft T n i).val (τ w) (H (dyadicLeft T n i) w)*
    ((w ((dyadicLeft T n i).val+dyadicStepWidth T n)-w (dyadicLeft T n i).val)^2-
      (dyadicStepWidth T n:ℝ))

private theorem actualRawStoppedQV_factor (T : ℝ≥0)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ w : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t w|≤C) :
    ∃ g : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ,
      (∀ t,Measurable (g t)) ∧
      (∀ t w,g t (fun q : Iic t.val => w q.val)=strictStoppedValue t.val (τ w) (H t w)) ∧
      (∀ t,MemLp (fun w : C(ℝ≥0,ℝ) => g t (fun q : Iic t.val => w q.val)) 2 pathLaw) ∧
      ∀ t,∀ᵐ w : C(ℝ≥0,ℝ) ∂pathLaw,|g t (fun q : Iic t.val => w q.val)|≤C := by
  obtain ⟨a,ha,he⟩ := actualRawProcess_factor T H hHN
  have hA (t : Icc 0 T) : MemLp (fun w : C(ℝ≥0,ℝ) => a t (fun q : Iic t.val => w q.val)) 2 pathLaw := by
    have hfun : (fun w : C(ℝ≥0,ℝ) => a t (fun q : Iic t.val => w q.val))=H t := funext (he t)
    rw [hfun]
    exact actualRawProcess_memLp T H hHN C hbound t
  have hex (t : Icc 0 T) := actual_strict_stopped_coefficient_factor τ hτ t.val (a t) (ha t) (hA t)
  choose g hg hge hGL2 using hex
  have hEq (t : Icc 0 T) (w : C(ℝ≥0,ℝ)) :
      g t (fun q : Iic t.val => w q.val)=strictStoppedValue t.val (τ w) (H t w) := by
    rw [hge t w,he t w]
  refine ⟨g,hg,hEq,hGL2,?_⟩
  intro t
  filter_upwards [hbound] with w hw
  rw [hEq t w]
  unfold strictStoppedValue
  split_ifs
  · exact hw t
  · simpa only [abs_zero] using hC

private theorem actualRawStoppedDyadicQVSum_eq_factor (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (g : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (he : ∀ t w,g t (fun q : Iic t.val => w q.val)=strictStoppedValue t.val (τ w) (H t w)) :
    actualRawStoppedDyadicQVSum T n τ H=actualDyadicQVSum T n g := by
  funext w
  unfold actualRawStoppedDyadicQVSum actualDyadicQVSum
  apply Finset.sum_congr rfl
  intro i _
  rw [he]

private theorem actualRawStoppedDyadicQVSum_memLp_two (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ w : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t w|≤C) :
    MemLp (actualRawStoppedDyadicQVSum T n τ H) 2 pathLaw := by
  obtain ⟨g,hg,he,hL2,hgB⟩ := actualRawStoppedQV_factor T τ hτ H hHN C hC hbound
  rw [actualRawStoppedDyadicQVSum_eq_factor T n τ H g he]
  exact actualDyadicQVSum_memLp_two T n g hg hL2

private theorem actualRawStoppedDyadicQVSum_second_moment_bound (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ w : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t w|≤C) :
    (∫ w : C(ℝ≥0,ℝ),(actualRawStoppedDyadicQVSum T n τ H w)^2 ∂pathLaw)≤
      2*(standardFourthConstant+1)*C^2*(T:ℝ)*(dyadicStepWidth T n:ℝ) := by
  obtain ⟨g,hg,he,hL2,hgB⟩ := actualRawStoppedQV_factor T τ hτ H hHN C hC hbound
  rw [actualRawStoppedDyadicQVSum_eq_factor T n τ H g he]
  exact actualDyadicQVSum_second_moment_bound T n g hg hL2 C hC hgB

private theorem actualRawStoppedDyadicQVSum_second_moment_tendsto_zero (T : ℝ≥0)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ w : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t w|≤C) :
    Tendsto (fun n => ∫ w : C(ℝ≥0,ℝ),(actualRawStoppedDyadicQVSum T n τ H w)^2 ∂pathLaw)
      atTop (𝓝 0) := by
  obtain ⟨g,hg,he,hL2,hgB⟩ := actualRawStoppedQV_factor T τ hτ H hHN C hC hbound
  have heq (n : ℕ) : actualRawStoppedDyadicQVSum T n τ H=actualDyadicQVSum T n g :=
    actualRawStoppedDyadicQVSum_eq_factor T n τ H g he
  simpa only [heq] using actualDyadicQVSum_second_moment_tendsto_zero T g hg hL2 C hC hgB

private theorem actualRawStoppedDyadicQVSum_tendstoInMeasure (T : ℝ≥0)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ w : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t w|≤C) :
    TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicQVSum T n τ H) atTop (fun _ => (0:ℝ)) := by
  have hI (n : ℕ) : Integrable (fun w : C(ℝ≥0,ℝ) =>
      (actualRawStoppedDyadicQVSum T n τ H w-(0:ℝ))^2) pathLaw := by
    simpa only [sub_zero] using
      (actualRawStoppedDyadicQVSum_memLp_two T n τ hτ H hHN C hC hbound).integrable_sq
  apply actual_square_moment_inMeasure (fun n => actualRawStoppedDyadicQVSum T n τ H) 0 hI
  simpa only [sub_zero] using
    actualRawStoppedDyadicQVSum_second_moment_tendsto_zero T τ hτ H hHN C hC hbound

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
