module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawAdaptedSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime

/-! Actual finite-sum L2 localization cost. No independence between a future
hitting event and a Brownian cell is assumed: late coefficients are adapted
at their true left endpoints and actual finite-sum isometry is consumed. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_raw_localization_finite_cost (T : ℝ≥0) (n : ℕ)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C) :
    MemLp (fun W : C(ℝ≥0,ℝ) => actualRawStoppedDyadicSum T n (fun _ => ∞) H W-
      actualRawStoppedDyadicSum T n τ H W) 2 pathLaw ∧
    (∫ W : C(ℝ≥0,ℝ),(actualRawStoppedDyadicSum T n (fun _ => ∞) H W-
      actualRawStoppedDyadicSum T n τ H W)^2 ∂pathLaw)≤
        C^2*(T:ℝ)*pathLaw.real {W : C(ℝ≥0,ℝ) | τ W≤(T:ℝ≥0∞)} := by
  classical
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  let s : Fin (2^n) → ℝ≥0 := fun i => (dyadicLeft T n i).val
  let u : Fin (2^n) → ℝ≥0 := fun _ => dyadicStepWidth T n
  let D : Fin (2^n) → C(ℝ≥0,ℝ) → ℝ := fun i W =>
    H (dyadicLeft T n i) W-strictStoppedValue (s i) (τ W) (H (dyadicLeft T n i) W)
  let E : Set C(ℝ≥0,ℝ) := {W | τ W≤(T:ℝ≥0∞)}
  have hE : MeasurableSet E := (actualBrownianNatural.le T) _ (hτ.measurableSet_le T)
  have hDN (i : Fin (2^n)) : Measurable[actualBrownianNatural (s i)] (D i) := by
    have hStop : Measurable[actualBrownianNatural (s i)]
        (fun W : C(ℝ≥0,ℝ) => strictStoppedValue (s i) (τ W) (H (dyadicLeft T n i) W)) := by
      unfold strictStoppedValue
      exact Measurable.ite (actual_strict_survival_natural τ hτ (s i)) (hHN _) measurable_const
    exact (hHN _).sub hStop
  have hDB (i : Fin (2^n)) : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,|D i W|≤C := by
    filter_upwards [hbound] with W hW
    dsimp only [D]
    unfold strictStoppedValue
    split_ifs
    · simpa only [sub_self,abs_zero] using hC
    · simpa only [sub_zero] using hW (dyadicLeft T n i)
  have hDL (i : Fin (2^n)) : MemLp (D i) 2 pathLaw := by
    apply MemLp.of_bound ((hDN i).mono (actualBrownianNatural.le _) le_rfl).aestronglyMeasurable C
    filter_upwards [hDB i] with W hW
    simpa only [Real.norm_eq_abs] using hW
  have hDI (i : Fin (2^n)) :
      (∫ W : C(ℝ≥0,ℝ),(D i W)^2 ∂pathLaw)≤C^2*pathLaw.real E := by
    have hUpper : Integrable (E.indicator (fun _ : C(ℝ≥0,ℝ) => C^2)) pathLaw :=
      (integrable_const (C^2)).indicator hE
    have hpoint : (fun W : C(ℝ≥0,ℝ) => (D i W)^2)≤ᵐ[pathLaw]
        E.indicator (fun _ : C(ℝ≥0,ℝ) => C^2) := by
      filter_upwards [hbound] with W hW
      by_cases he : W∈E
      · rw [Set.indicator_of_mem he]
        have hd : |D i W|≤C := by
          dsimp only [D]
          unfold strictStoppedValue
          split_ifs
          · simpa only [sub_self,abs_zero] using hC
          · simpa only [sub_zero] using hW (dyadicLeft T n i)
        nlinarith [sq_abs (D i W),abs_nonneg (D i W)]
      · rw [Set.indicator_of_notMem he]
        have hτT : (T:ℝ≥0∞)<τ W := lt_of_not_ge he
        have hsT : (s i:ℝ≥0∞)≤(T:ℝ≥0∞) := by exact_mod_cast (dyadicLeft T n i).property.2
        have hactive : (s i:ℝ≥0∞)<τ W := hsT.trans_lt hτT
        simp only [D,strictStoppedValue,if_pos hactive,sub_self,zero_pow (by decide : (2:ℕ)≠0),le_refl]
    have hi := integral_mono_ae (hDL i).integrable_sq hUpper hpoint
    rw [integral_indicator hE,setIntegral_const] at hi
    simpa only [smul_eq_mul,mul_comm] using hi
  have hm := actualRawAdaptedSum_moments s u (actual_dyadic_grid_order T n) D hDN hDL
  have heq : (fun W : C(ℝ≥0,ℝ) => actualRawStoppedDyadicSum T n (fun _ => ∞) H W-
      actualRawStoppedDyadicSum T n τ H W)=actualRawAdaptedSum s u D := by
    funext W
    unfold actualRawStoppedDyadicSum actualRawAdaptedSum
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [D,s,u]
    rw [strictStoppedValue,if_pos ENNReal.coe_lt_top]
    ring
  rw [heq]
  refine ⟨hm.1,?_⟩
  have hi : (∫ W : C(ℝ≥0,ℝ),(actualRawStoppedDyadicSum T n (fun _ => ∞) H W-
      actualRawStoppedDyadicSum T n τ H W)^2 ∂pathLaw)=
      ∫ W : C(ℝ≥0,ℝ),(actualRawAdaptedSum s u D W)^2 ∂pathLaw := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun W => congrArg (fun x : ℝ => x^2) (congrFun heq W))
  rw [hi,hm.2.2]
  calc
    _ ≤ ∑ _i : Fin (2^n),(dyadicStepWidth T n:ℝ)*(C^2*pathLaw.real E) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hDI i) (dyadicStepWidth T n).coe_nonneg
    _ = C^2*(T:ℝ)*pathLaw.real E := by
      have ht : (((2^n:ℕ):ℝ)*(dyadicStepWidth T n:ℝ))=(T:ℝ) := by
        exact_mod_cast actual_dyadic_clock_total T n
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←ht]
      ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
