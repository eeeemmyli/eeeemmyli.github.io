module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedDyadicSum
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

private theorem generic_raw_stopped_finite_past_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T s : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : Icc 0 T → Ω → ℝ) (hHN : ∀ t,Measurable[F t.val] (H t))
    (C : ℝ) (hC : 0≤C) (hHB : ∀ᵐ ω : Ω ∂μ,∀ t : Icc 0 T,|H t ω|≤C)
    (A : Ω → ℝ) (hAN : Measurable[F s] A)
    (D : ℝ) (hD : 0≤D) (hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤D) :
    (∫ ω : Ω,A ω*(genericRawStoppedDyadicSum T n τ H W ω-
      genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W ω) ∂μ)=0 := by
  let B (t : Icc 0 T) (ω : Ω) : ℝ := if s≤t.val then A ω*H t ω else 0
  have hBN (t : Icc 0 T) : Measurable[F t.val] (B t) := by
    by_cases hs : s≤t.val
    · simp only [B,if_pos hs]
      exact (hAN.mono (F.mono hs) le_rfl).mul (hHN t)
    · simpa only [B,if_neg hs] using (measurable_const : Measurable[F t.val] (fun _ : Ω => (0:ℝ)))
  have hBL2 (t : Icc 0 T) : MemLp (B t) 2 μ := by
    apply MemLp.of_bound ((hBN t).mono (F.le _) le_rfl).aestronglyMeasurable (D*C)
    filter_upwards [hHB,hAB] with ω hH hA
    rw [Real.norm_eq_abs]
    dsimp only [B]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul hA (hH t) (abs_nonneg _) hD
    · simpa only [abs_zero] using mul_nonneg hD hC
  have hcoef (k : Fin (2^n)) (ω : Ω) : A ω*
      ((if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then H (dyadicLeft T n k) ω else 0)-
       (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0))=
      (if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then B (dyadicLeft T n k) ω else 0) := by
    by_cases hs : s≤(dyadicLeft T n k).val
    · have hnot : ¬((dyadicLeft T n k).val:ℝ≥0∞)<(s:ℝ≥0∞) := not_lt_of_ge (by exact_mod_cast hs)
      simp only [lt_min_iff,hnot,and_false,if_false,sub_zero,B,if_pos hs]
      split_ifs <;> ring
    · have hlt : ((dyadicLeft T n k).val:ℝ≥0∞)<(s:ℝ≥0∞) := by exact_mod_cast lt_of_not_ge hs
      simp only [lt_min_iff,hlt,and_true,sub_self,mul_zero,B,if_neg hs,ite_self]
  have he : (fun ω : Ω => A ω*(genericRawStoppedDyadicSum T n τ H W ω-
      genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W ω))=
      genericRawStoppedDyadicSum T n τ B W := by
    funext ω
    unfold genericRawStoppedDyadicSum
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = (A ω*((if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then H (dyadicLeft T n k) ω else 0)-
        (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0)))*
        (W ω ((dyadicLeft T n k).val+dyadicStepWidth T n)-W ω (dyadicLeft T n k).val) := by ring
      _ = _ := by rw [hcoef]
  rw [he]
  exact (generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ B hBN hBL2).2.1

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
