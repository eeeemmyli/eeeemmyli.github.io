module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericMeanSquareModulus
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericIntegerRefinementCost
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

private theorem generic_integer_coarse_fine_distance_bound (M m : ℕ) (u : ℝ≥0) (a : Fin (M*m)) :
    dist (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)) ((a.val:ℝ≥0)*u)≤((m:ℝ≥0)*u:ℝ) := by
  let q : Fin M×Fin m := finProdFinEquiv.symm a
  have he := congrArg (fun b : Fin (M*m) => b.val) (finProdFinEquiv.apply_symm_apply a)
  change q.2.val+m*q.1.val=a.val at he
  have hidx : a.val≤q.1.val*m+m := by
    have hq := q.2.isLt
    rw [Nat.mul_comm q.1.val m]
    omega
  have hi : (a.val:ℝ≥0)*u≤(q.1.val:ℝ≥0)*((m:ℝ≥0)*u)+(m:ℝ≥0)*u := by
    have H := mul_le_mul_of_nonneg_right (show (a.val:ℝ≥0)≤((q.1.val*m+m:ℕ):ℝ≥0) by exact_mod_cast hidx) (show (0:ℝ≥0)≤u from zero_le)
    simpa only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc] using H
  have hlo := generic_integer_coarse_time_le_fine M m u a
  change |(((q.1.val:ℝ≥0)*((m:ℝ≥0)*u)):ℝ)-(((a.val:ℝ≥0)*u):ℝ)|≤_
  have hlr : (((q.1.val:ℝ≥0)*((m:ℝ≥0)*u)):ℝ)≤(((a.val:ℝ≥0)*u):ℝ) := by exact_mod_cast hlo
  have hir : (((a.val:ℝ≥0)*u):ℝ)≤(((q.1.val:ℝ≥0)*((m:ℝ≥0)*u)):ℝ)+((m:ℝ≥0)*u:ℝ) := by exact_mod_cast hi
  rw [abs_of_nonpos (sub_nonpos.mpr hlr)]
  linarith

private theorem generic_integer_expected_coefficient_cost_uniform
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (hH : ∀ r,Measurable (H r))
    (hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun r : Icc 0 T => H r.val ω))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ r : ℝ≥0,|H r ω|≤C) :
    ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧ ∀ (M m : ℕ) (u : ℝ≥0),
      ((M*m:ℕ):ℝ≥0)*u≤T → ((m:ℝ≥0)*u:ℝ)<δ →
      (∑ a : Fin (M*m),(u:ℝ)*(∫ ω : Ω,
        (H ((a.val:ℝ≥0)*u) ω-H (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)) ω)^2 ∂μ))≤(T:ℝ)*ε := by
  have hBc : ∀ᵐ ω : Ω ∂μ,∀ r : Icc 0 T,|H r.val ω|≤C :=
    hB.mono (fun ω hω r => hω r.val)
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := generic_bounded_integrand_uniform_mean_square μ T
    (fun r ω => H r.val ω) (fun r => hH r.val) hc C hC hBc ε hε
  refine ⟨δ,hδ,?_⟩
  intro M m u htotal hmesh
  have hEach (a : Fin (M*m)) : (∫ ω : Ω,
      (H ((a.val:ℝ≥0)*u) ω-H (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u)) ω)^2 ∂μ)≤ε := by
    have hfT : (a.val:ℝ≥0)*u≤T := (mul_le_mul_of_nonneg_right
      (show (a.val:ℝ≥0)≤((M*m:ℕ):ℝ≥0) by exact_mod_cast a.isLt.le) zero_le).trans htotal
    have hcT := (generic_integer_coarse_time_le_fine M m u a).trans hfT
    apply (hmod ⟨(a.val:ℝ≥0)*u,zero_le,hfT⟩
      ⟨((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u),zero_le,hcT⟩ ?_).le
    change dist ((a.val:ℝ≥0)*u) (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u))<δ
    rw [dist_comm]
    exact (generic_integer_coarse_fine_distance_bound M m u a).trans_lt hmesh
  calc
    _ ≤ ∑ _a : Fin (M*m),(u:ℝ)*ε := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hEach a) u.coe_nonneg)
    _ = (((M*m:ℕ):ℝ≥0)*u:ℝ)*ε := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast]
      ring
    _ ≤ (T:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast htotal) hε.le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
