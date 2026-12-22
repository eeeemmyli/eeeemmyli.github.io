module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedPrefixWindow
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.FlatBlockRefinement
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StrictStoppedCoefficient

/-! Actual arbitrary-integer refinement occupancy and coefficient costs.
No floor/cardinality argument or finite-tau assumption. The complete literal
uniform-grid endpoint and the ADMITTED arbitrary flat-block identity suffice. -/
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open StochasticIntegration
noncomputable section

private theorem generic_uniform_occupancy_endpoint (N : ℕ) (u : ℝ≥0) (τ : ℝ≥0∞) :
    ∃ q : ℝ≥0,boundedStopClock τ ((N:ℝ≥0)*u)≤q ∧
      q≤boundedStopClock τ ((N:ℝ≥0)*u)+u ∧
      (∑ k : Fin N,if (((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ then (u:ℝ) else 0)=(q:ℝ) := by
  let G : C(ℝ≥0,ℝ) := ⟨fun r => (r:ℝ),NNReal.continuous_coe⟩
  obtain ⟨m,hm,hSum,hlo,hhi⟩ := stopped_uniform_grid_endpoint G u τ N
  refine ⟨(m:ℝ≥0)*u,hlo,hhi,?_⟩
  have hInc (k : ℕ) : G (((k+1:ℕ):ℝ≥0)*u)-G ((k:ℝ≥0)*u)=(u:ℝ) := by
    dsimp only [G,ContinuousMap.coe_mk]
    push_cast
    ring
  simp_rw [hInc] at hSum
  have he := Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if (((k:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ then (u:ℝ) else 0) N
  rw [he]
  simpa [G,ENNReal.coe_mul,NNReal.coe_mul] using hSum

private theorem generic_integer_occupancy_coarse_fine_bound (M m : ℕ) (u : ℝ≥0) (τ : ℝ≥0∞) :
    (∑ j : Fin M,if (((j.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0):ℝ≥0∞)<τ then (((m:ℝ≥0)*u : ℝ≥0):ℝ) else 0)-
    (∑ a : Fin (M*m),if (((a.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ then (u:ℝ) else 0)≤(((m:ℝ≥0)*u : ℝ≥0):ℝ) := by
  obtain ⟨qc,hclo,hchi,hc⟩ := generic_uniform_occupancy_endpoint M ((m:ℝ≥0)*u) τ
  obtain ⟨qf,hflo,hfhi,hf⟩ := generic_uniform_occupancy_endpoint (M*m) u τ
  have htotal : ((M*m:ℕ):ℝ≥0)*u=(M:ℝ≥0)*((m:ℝ≥0)*u) := by push_cast;ring
  rw [htotal] at hflo
  rw [hc,hf]
  simp only [NNReal.coe_mul, NNReal.coe_natCast]
  have h1 : (qc:ℝ)≤(boundedStopClock τ ((M:ℝ≥0)*((m:ℝ≥0)*u)):ℝ)+(((m:ℝ≥0)*u : ℝ≥0):ℝ) := by exact_mod_cast hchi
  have h2 : (boundedStopClock τ ((M:ℝ≥0)*((m:ℝ≥0)*u)):ℝ)≤(qf:ℝ) := by exact_mod_cast hflo
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at h1
  linarith

private theorem generic_integer_repeated_coarse_occupancy (M m : ℕ) (u : ℝ≥0) (τ : ℝ≥0∞) :
    (∑ a : Fin (M*m),(if (((((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0)):ℝ≥0∞)<τ then (1:ℝ) else 0)*(u:ℝ))=
      ∑ j : Fin M,if (((j.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0):ℝ≥0∞)<τ then (((m:ℝ≥0)*u : ℝ≥0):ℝ) else 0 := by
  let G : C(ℝ≥0,ℝ) := ⟨fun r => (r:ℝ),NNReal.continuous_coe⟩
  have hFlat := actual_flat_block_refinement M m u
    (fun j _ => if (((j.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0):ℝ≥0∞)<τ then (1:ℝ) else 0) G
  have hInc (d : ℝ≥0) (k : ℕ) : G (((k+1:ℕ):ℝ≥0)*d)-G ((k:ℝ≥0)*d)=(d:ℝ) := by
    dsimp only [G,ContinuousMap.coe_mk]
    push_cast
    ring
  simp_rw [hInc] at hFlat
  simpa only [ite_mul,one_mul,zero_mul,NNReal.coe_mul] using hFlat

private theorem generic_integer_flat_straddle_cost (M m : ℕ) (u : ℝ≥0) (τ : ℝ≥0∞) :
    (∑ a : Fin (M*m),(u:ℝ)*
      ((if (((((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0)):ℝ≥0∞)<τ then (1:ℝ) else 0)-
       (if (((a.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ then 1 else 0)))≤(((m:ℝ≥0)*u : ℝ≥0):ℝ) := by
  have hc : (∑ a : Fin (M*m),(u:ℝ)*
      (if (((((finProdFinEquiv.symm a).1.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0)):ℝ≥0∞)<τ then (1:ℝ) else 0))=
      ∑ j : Fin M,if (((j.val:ℝ≥0)*((m:ℝ≥0)*u) : ℝ≥0):ℝ≥0∞)<τ then (((m:ℝ≥0)*u : ℝ≥0):ℝ) else 0 := by
    rw [←generic_integer_repeated_coarse_occupancy M m u τ]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hf : (∑ a : Fin (M*m),(u:ℝ)*(if (((a.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ then (1:ℝ) else 0))=
      ∑ a : Fin (M*m),if (((a.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ then (u:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp only [mul_one,mul_zero]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,hc,hf]
  exact generic_integer_occupancy_coarse_fine_bound M m u τ

private theorem generic_integer_strict_coefficient_cost (c f : ℝ≥0) (hcf : c≤f) (τ : ℝ≥0∞)
    (a b C : ℝ) (hC : 0≤C) (hb : |b|≤C) :
    (strictStoppedValue f τ b-strictStoppedValue c τ a)^2≤
      2*(b-a)^2+2*C^2*((if (c:ℝ≥0∞)<τ then (1:ℝ) else 0)-(if (f:ℝ≥0∞)<τ then 1 else 0)) := by
  have hI : (if (c:ℝ≥0∞)<τ ∧ τ≤(f:ℝ≥0∞) then (1:ℝ) else 0)=
      ((if (c:ℝ≥0∞)<τ then (1:ℝ) else 0)-(if (f:ℝ≥0∞)<τ then 1 else 0)) := by
    have hcf' : (c:ℝ≥0∞)≤(f:ℝ≥0∞) := by exact_mod_cast hcf
    by_cases hc : (c:ℝ≥0∞)<τ
    · by_cases hf : (f:ℝ≥0∞)<τ
      · simp [hc,hf,not_le.mpr hf]
      · simp [hc,hf,le_of_not_gt hf]
    · have hf : ¬(f:ℝ≥0∞)<τ := fun H => hc (hcf'.trans_lt H)
      simp [hc,hf]
  have hBound := strictStoppedValue_square_cost c f hcf τ a b C hC hb
  rw [hI] at hBound
  convert hBound using 1 <;> ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
