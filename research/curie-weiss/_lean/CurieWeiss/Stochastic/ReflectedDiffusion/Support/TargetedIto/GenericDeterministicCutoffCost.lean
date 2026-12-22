module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedDyadicSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DeterministicCutoffOccupancy
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

private theorem generic_cutoff_coefficient_square_cost (q τ : ℝ≥0∞) (s t : ℝ≥0) (hst : s≤t)
    (a C : ℝ) (hC : 0≤C) (ha : |a|≤C) :
    ((if q<min τ (t:ℝ≥0∞) then a else 0)-(if q<min τ (s:ℝ≥0∞) then a else 0))^2≤
      C^2*((if q<min τ (t:ℝ≥0∞) then (1:ℝ) else 0)-(if q<min τ (s:ℝ≥0∞) then 1 else 0)) := by
  have hmin : min τ (s:ℝ≥0∞)≤min τ (t:ℝ≥0∞) := min_le_min le_rfl (by exact_mod_cast hst)
  by_cases ht : q<min τ (t:ℝ≥0∞)
  · by_cases hs : q<min τ (s:ℝ≥0∞)
    · simp only [if_pos ht,if_pos hs,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,le_refl]
    · simp only [if_pos ht,if_neg hs,sub_zero,mul_one]
      have H := mul_self_le_mul_self (abs_nonneg a) ha
      simpa only [←pow_two,sq_abs] using H
  · have hs : ¬q<min τ (s:ℝ≥0∞) := fun hs => ht (hs.trans_le hmin)
    simp only [if_neg ht,if_neg hs,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,le_refl]

private theorem generic_raw_deterministic_cutoff_L2_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T s t : ℝ≥0) (hst : s≤t) (n : ℕ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : Icc 0 T → Ω → ℝ) (hHN : ∀ r,Measurable[F r.val] (H r))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ r : Icc 0 T,|H r ω|≤C) :
    MemLp (fun ω : Ω => genericRawStoppedDyadicSum T n (fun η => min (τ η) (t:ℝ≥0∞)) H W ω-
      genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W ω) 2 μ ∧
    (∫ ω : Ω,(genericRawStoppedDyadicSum T n (fun η => min (τ η) (t:ℝ≥0∞)) H W ω-
      genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W ω)^2 ∂μ)≤
      C^2*((t:ℝ)-(s:ℝ)+(dyadicStepWidth T n:ℝ)) := by
  let G (k : Fin (2^n)) (ω : Ω) : ℝ :=
    (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0)-
    (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0)
  have hGN (k : Fin (2^n)) : Measurable[F (dyadicLeft T n k).val] (G k) :=
    (Measurable.ite ((hτ.min_const t).measurableSet_gt _) (hHN _) measurable_const).sub
      (Measurable.ite ((hτ.min_const s).measurableSet_gt _) (hHN _) measurable_const)
  have hGL2 (k : Fin (2^n)) : MemLp (G k) 2 μ := by
    apply MemLp.of_bound ((hGN k).mono (F.le _) le_rfl).aestronglyMeasurable (2*C)
    filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs]
    dsimp only [G]
    calc
      _ ≤ |if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0|+
        |if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0| := by
          simpa only [sub_zero,zero_sub,abs_neg] using
            (abs_sub_le
              (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0)
              (0:ℝ)
              (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0))
      _ ≤ C+C := add_le_add (by split_ifs <;> first | exact hω _ | simpa only [abs_zero] using hC)
        (by split_ifs <;> first | exact hω _ | simpa only [abs_zero] using hC)
      _ = 2*C := by ring
  have hMom := generic_filtered_finite_cells_isometry μ F W hW
    (fun k : Fin (2^n) => (dyadicLeft T n k).val) (fun _ => dyadicStepWidth T n)
    (actual_dyadic_grid_order T n) G hGN hGL2
  have hEq : (fun ω : Ω => genericRawStoppedDyadicSum T n (fun η => min (τ η) (t:ℝ≥0∞)) H W ω-
      genericRawStoppedDyadicSum T n (fun η => min (τ η) (s:ℝ≥0∞)) H W ω)=
      (fun ω => ∑ k : Fin (2^n),G k ω*(W ω ((dyadicLeft T n k).val+dyadicStepWidth T n)-W ω (dyadicLeft T n k).val)) := by
    funext ω
    unfold genericRawStoppedDyadicSum
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [G]
    ring
  rw [hEq]
  refine ⟨hMom.1,?_⟩
  have hEqPoint (ω : Ω) := congrFun hEq ω
  simp_rw [hEqPoint]
  rw [hMom.2.2]
  have hGI : Integrable (fun ω : Ω => ∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*(G k ω)^2) μ :=
    integrable_finsetSum _ (fun k _ => (hGL2 k).integrable_sq.const_mul _)
  have he : (∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*(∫ ω : Ω,(G k ω)^2 ∂μ))=
      ∫ ω : Ω,∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*(G k ω)^2 ∂μ := by
    rw [integral_finsetSum _ (fun k _ => (hGL2 k).integrable_sq.const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
  rw [he]
  have hPoint : ∀ᵐ ω : Ω ∂μ,(∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*(G k ω)^2)≤
      C^2*((t:ℝ)-(s:ℝ)+(dyadicStepWidth T n:ℝ)) := by
    filter_upwards [hB] with ω hω
    calc
      _ ≤ ∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*C^2*
          ((if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) then (1:ℝ) else 0)-
           (if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (generic_cutoff_coefficient_square_cost ((dyadicLeft T n k).val:ℝ≥0∞) (τ ω) s t hst
            (H (dyadicLeft T n k) ω) C hC (hω _)) (dyadicStepWidth T n).coe_nonneg
      _ = C^2*((∑ k : Fin (2^n),if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) then (dyadicStepWidth T n:ℝ) else 0)-
        (∑ k : Fin (2^n),if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (s:ℝ≥0∞) then (dyadicStepWidth T n:ℝ) else 0)) := by
        rw [←Finset.sum_sub_distrib,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (generic_cutoff_occupancy_difference_bound T s t hst (τ ω) n) (sq_nonneg C)
  have hInt := integral_mono_ae hGI (integrable_const (C^2*((t:ℝ)-(s:ℝ)+(dyadicStepWidth T n:ℝ)))) hPoint
  simpa only [integral_const,probReal_univ,one_smul] using hInt

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
