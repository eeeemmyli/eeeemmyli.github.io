module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.IntegerOccupancyCost
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFiniteCellIsometry
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

private theorem generic_integer_coarse_time_le_fine (M m : ℕ) (u : ℝ≥0) (a : Fin (M*m)) :
    ((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)≤(a.val:ℝ≥0)*u := by
  let q : Fin M×Fin m := finProdFinEquiv.symm a
  have he := congrArg (fun b : Fin (M*m) => b.val) (finProdFinEquiv.apply_symm_apply a)
  change q.2.val+m*q.1.val=a.val at he
  have hidx : q.1.val*m≤a.val := by rw [Nat.mul_comm]; omega
  have hcast : (q.1.val:ℝ≥0)*(m:ℝ≥0)≤(a.val:ℝ≥0) := by exact_mod_cast hidx
  change (q.1.val:ℝ≥0)*((m:ℝ≥0)*u)≤(a.val:ℝ≥0)*u
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hcast zero_le

private theorem generic_integer_flat_grid_order (N : ℕ) (u : ℝ≥0) (a b : Fin N) (hab : a<b) :
    (a.val:ℝ≥0)*u+u≤(b.val:ℝ≥0)*u := by
  have hi : ((a.val+1:ℕ):ℝ≥0)≤(b.val:ℝ≥0) := by exact_mod_cast Nat.succ_le_of_lt hab
  calc
    _ = ((a.val+1:ℕ):ℝ≥0)*u := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi zero_le

private theorem generic_integer_refinement_square_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (M m : ℕ) (u : ℝ≥0) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : ℝ≥0 → Ω → ℝ) (hHN : ∀ r,Measurable[F r] (H r))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ r : ℝ≥0,|H r ω|≤C) :
    let c : Fin (M*m) → ℝ≥0 := fun a => ((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u);
    let f : Fin (M*m) → ℝ≥0 := fun a => (a.val:ℝ≥0)*u;
    let G : Fin (M*m) → Ω → ℝ := fun a ω =>
      strictStoppedValue (f a) (τ ω) (H (f a) ω)-strictStoppedValue (c a) (τ ω) (H (c a) ω);
    MemLp (fun ω : Ω => ∑ a : Fin (M*m),G a ω*(W ω (f a+u)-W ω (f a))) 2 μ ∧
    (∫ ω : Ω,(∑ a : Fin (M*m),G a ω*(W ω (f a+u)-W ω (f a)))^2 ∂μ)≤
      2*(∑ a : Fin (M*m),(u:ℝ)*(∫ ω : Ω,(H (f a) ω-H (c a) ω)^2 ∂μ))+2*C^2*((m:ℝ≥0)*u:ℝ) := by
  dsimp only
  let c : Fin (M*m) → ℝ≥0 := fun a => ((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)
  let f : Fin (M*m) → ℝ≥0 := fun a => (a.val:ℝ≥0)*u
  let G : Fin (M*m) → Ω → ℝ := fun a ω =>
    strictStoppedValue (f a) (τ ω) (H (f a) ω)-strictStoppedValue (c a) (τ ω) (H (c a) ω)
  have hTime (a : Fin (M*m)) : c a≤f a := generic_integer_coarse_time_le_fine M m u a
  have hS (r : ℝ≥0) : Measurable[F r] (fun ω : Ω => strictStoppedValue r (τ ω) (H r ω)) :=
    Measurable.ite (hτ.measurableSet_gt r) (hHN r) measurable_const
  have hGN (a : Fin (M*m)) : Measurable[F (f a)] (G a) :=
    (hS (f a)).sub ((hS (c a)).mono (F.mono (hTime a)) le_rfl)
  have hHL2 (r : ℝ≥0) : MemLp (H r) 2 μ := by
    apply MemLp.of_bound ((hHN r).mono (F.le r) le_rfl).aestronglyMeasurable C
    filter_upwards [hB] with ω hω
    simpa only [Real.norm_eq_abs] using hω r
  have hGL2 (a : Fin (M*m)) : MemLp (G a) 2 μ := by
    apply MemLp.of_bound ((hGN a).mono (F.le _) le_rfl).aestronglyMeasurable (2*C)
    filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs]
    dsimp only [G]
    calc
      _ ≤ |strictStoppedValue (f a) (τ ω) (H (f a) ω)|+|strictStoppedValue (c a) (τ ω) (H (c a) ω)| := abs_sub _ _
      _ ≤ C+C := add_le_add
        (by unfold strictStoppedValue;split_ifs <;> first | exact hω _ | simpa only [abs_zero] using hC)
        (by unfold strictStoppedValue;split_ifs <;> first | exact hω _ | simpa only [abs_zero] using hC)
      _ = 2*C := by ring
  have hDL2 (a : Fin (M*m)) : MemLp (fun ω : Ω => H (f a) ω-H (c a) ω) 2 μ :=
    (hHL2 (f a)).sub (hHL2 (c a))
  have hMom := generic_filtered_finite_cells_isometry μ F W hW f (fun _ => u)
    (generic_integer_flat_grid_order (M*m) u) G hGN hGL2
  refine ⟨hMom.1,?_⟩
  rw [hMom.2.2]
  have hGI : Integrable (fun ω : Ω => ∑ a : Fin (M*m),(u:ℝ)*(G a ω)^2) μ :=
    integrable_finsetSum _ (fun a _ => (hGL2 a).integrable_sq.const_mul _)
  have hDI : Integrable (fun ω : Ω => ∑ a : Fin (M*m),(u:ℝ)*(H (f a) ω-H (c a) ω)^2) μ :=
    integrable_finsetSum _ (fun a _ => (hDL2 a).integrable_sq.const_mul _)
  have he : (∑ a : Fin (M*m),(u:ℝ)*(∫ ω : Ω,(G a ω)^2 ∂μ))=
      ∫ ω : Ω,∑ a : Fin (M*m),(u:ℝ)*(G a ω)^2 ∂μ := by
    rw [integral_finsetSum _ (fun a _ => (hGL2 a).integrable_sq.const_mul _)]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul]
  rw [he]
  have hPoint : ∀ᵐ ω : Ω ∂μ,(∑ a : Fin (M*m),(u:ℝ)*(G a ω)^2)≤
      2*(∑ a : Fin (M*m),(u:ℝ)*(H (f a) ω-H (c a) ω)^2)+2*C^2*((m:ℝ≥0)*u:ℝ) := by
    filter_upwards [hB] with ω hω
    calc
      _ ≤ ∑ a : Fin (M*m),(u:ℝ)*(2*(H (f a) ω-H (c a) ω)^2+
          2*C^2*((if (c a:ℝ≥0∞)<τ ω then (1:ℝ) else 0)-(if (f a:ℝ≥0∞)<τ ω then 1 else 0))) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left
          (generic_integer_strict_coefficient_cost (c a) (f a) (hTime a) (τ ω)
            (H (c a) ω) (H (f a) ω) C hC (hω _)) u.coe_nonneg
      _ = 2*(∑ a : Fin (M*m),(u:ℝ)*(H (f a) ω-H (c a) ω)^2)+2*C^2*
          (∑ a : Fin (M*m),(u:ℝ)*((if (c a:ℝ≥0∞)<τ ω then (1:ℝ) else 0)-(if (f a:ℝ≥0∞)<τ ω then 1 else 0))) := by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ _ := by
        have hCost := mul_le_mul_of_nonneg_left
          (generic_integer_flat_straddle_cost M m u (τ ω)) (show 0≤2*C^2 by positivity)
        refine add_le_add le_rfl ?_
        simpa only [c, f, NNReal.coe_mul, NNReal.coe_natCast] using hCost
  have hInt := integral_mono_ae hGI ((hDI.const_mul 2).add (integrable_const _)) hPoint
  calc
    _ ≤ ∫ ω : Ω,2*(∑ a : Fin (M*m),(u:ℝ)*(H (f a) ω-H (c a) ω)^2)+2*C^2*((m:ℝ≥0)*u:ℝ) ∂μ := hInt
    _ = _ := by
      rw [integral_add (hDI.const_mul 2) (integrable_const _),integral_const_mul,
        integral_finsetSum _ (fun a _ => (hDL2 a).integrable_sq.const_mul _)]
      simp_rw [integral_const_mul]
      simp only [integral_const,probReal_univ,one_smul, c, f]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
