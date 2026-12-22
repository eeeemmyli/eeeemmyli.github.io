module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicSummability
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Private dyadic floor-approximant Cauchy bridge. Deterministic premises are
exactly duplicate consistency and the proved eventual adjacent bounds; no
continuity or Cauchy premise is assumed. The actual-law theorem obtains all
nonnegative times on one full-measure event by countably many integer
horizons, not a false countability assertion about nonnegative-real time.
This module does not construct a continuous path or claim continuity.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private def dyadicFloorIndex (s : ℝ≥0) (n : ℕ) : ℕ := ⌊(s : ℝ) * (2 : ℝ)^n⌋₊
private def floorApproximant (x : ℕ → ℝ) (s : ℝ≥0) (n : ℕ) : ℝ :=
  x (Nat.pair n (dyadicFloorIndex s n))

private theorem dyadicFloorIndex_horizon (s : ℝ≥0) (T n : ℕ) (hs : (s : ℝ) ≤ (T : ℝ)) :
    dyadicFloorIndex s n ≤ T * 2^n := by
  have hp : 0 ≤ (2 : ℝ)^n := pow_nonneg (by norm_num) n
  have hf : (dyadicFloorIndex s n : ℝ) ≤ (s : ℝ) * (2 : ℝ)^n :=
    Nat.floor_le (mul_nonneg s.property hp)
  have hbound := hf.trans (mul_le_mul_of_nonneg_right hs hp)
  exact_mod_cast hbound

private theorem dyadicFloorIndex_binary (s : ℝ≥0) (n : ℕ) :
    dyadicFloorIndex s (n+1) = 2 * dyadicFloorIndex s n ∨
      dyadicFloorIndex s (n+1) = 2 * dyadicFloorIndex s n + 1 := by
  have hn : 0 ≤ (s : ℝ) * (2 : ℝ)^n := mul_nonneg s.property (pow_nonneg (by norm_num) n)
  have hn1 : 0 ≤ (s : ℝ) * (2 : ℝ)^(n+1) := mul_nonneg s.property (pow_nonneg (by norm_num) (n+1))
  have hlo : (dyadicFloorIndex s n : ℝ) ≤ (s : ℝ) * (2 : ℝ)^n := Nat.floor_le hn
  have hhi : (s : ℝ) * (2 : ℝ)^n < (dyadicFloorIndex s n : ℝ) + 1 :=
    Nat.lt_floor_add_one ((s : ℝ) * (2 : ℝ)^n)
  have hdouble : ((2 * dyadicFloorIndex s n : ℕ) : ℝ) ≤ (s : ℝ) * (2 : ℝ)^(n+1) := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ]
    nlinarith only [hlo]
  have hupper : (s : ℝ) * (2 : ℝ)^(n+1) < ((2 * dyadicFloorIndex s n + 2 : ℕ) : ℝ) := by
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ]
    nlinarith only [hhi]
  have hA : 2 * dyadicFloorIndex s n ≤ dyadicFloorIndex s (n+1) := Nat.le_floor hdouble
  have hB : dyadicFloorIndex s (n+1) < 2 * dyadicFloorIndex s n + 2 := (Nat.floor_lt hn1).mpr hupper
  omega

private theorem dyadic_parent_time (n k : ℕ) :
    dyadicTime (Nat.pair n k) = dyadicTime (Nat.pair (n+1) (2*k)) := by
  simp only [dyadicTime_pair]
  apply NNReal.eq
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat,
    Nat.cast_mul, Nat.cast_ofNat, NNReal.coe_mul, pow_succ]
  have hp : (2 : ℝ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hp] <;> ring

private theorem floorApproximant_increment_bound (x : ℕ → ℝ)
    (hdup : ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j)
    (T : ℕ) (s : ℝ≥0) (hs : (s : ℝ) ≤ (T : ℝ)) (n : ℕ)
    (hadj : ∀ k : ℕ, k < T*2^(n+1) →
      ‖x (Nat.pair (n+1) (k+1)) - x (Nat.pair (n+1) k)‖ ≤ dyadicRadius (n+1)) :
    dist (floorApproximant x s n) (floorApproximant x s (n+1)) ≤ dyadicRadius (n+1) := by
  have hparent := hdup (Nat.pair n (dyadicFloorIndex s n))
    (Nat.pair (n+1) (2 * dyadicFloorIndex s n)) (dyadic_parent_time n (dyadicFloorIndex s n))
  rw [dist_comm, dist_eq_norm]
  change ‖x (Nat.pair (n+1) (dyadicFloorIndex s (n+1))) -
    x (Nat.pair n (dyadicFloorIndex s n))‖ ≤ _
  rw [hparent]
  rcases dyadicFloorIndex_binary s n with heven | hodd
  · rw [heven, sub_self, norm_zero]
    exact (dyadicRadius_pos (n+1)).le
  · rw [hodd]
    apply hadj
    have hh := dyadicFloorIndex_horizon s T (n+1) hs
    omega

private theorem dyadicRadius_succ_le (n : ℕ) : dyadicRadius (n+1) ≤ dyadicRadius n := by
  change dyadicRadiusBase^(n+1) ≤ dyadicRadiusBase^n
  rw [pow_succ]
  calc
    _ ≤ dyadicRadiusBase^n * 1 :=
      mul_le_mul_of_nonneg_left dyadicRadiusBase_lt_one.le (pow_nonneg dyadicRadiusBase_pos.le n)
    _ = _ := mul_one _

private theorem floorApproximants_cauchy (x : ℕ → ℝ)
    (hdup : ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j)
    (T : ℕ) (s : ℝ≥0) (hs : (s : ℝ) ≤ (T : ℝ))
    (hctrl : ∀ᶠ n in atTop, ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n) :
    CauchySeq (fun n : ℕ => floorApproximant x s n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hctrl
  have he : ∀ᶠ n in atTop,
      dist (floorApproximant x s n) (floorApproximant x s (n+1)) ≤ dyadicRadius n := by
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro n hn
    exact (floorApproximant_increment_bound x hdup T s hs n (hN (n+1) (by omega))).trans
      (dyadicRadius_succ_le n)
  have hd : Summable (fun n : ℕ => dist (floorApproximant x s n) (floorApproximant x s (n+1))) := by
    apply dyadicRadius_summable.of_norm_bounded_eventually_nat
    filter_upwards [he] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hn
  exact cauchySeq_of_summable_dist (f := fun n : ℕ => floorApproximant x s n) hd

private theorem actual_all_times_floorApproximants_cauchy_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∀ s : ℝ≥0,
      CauchySeq (fun n : ℕ => floorApproximant x s n) := by
  filter_upwards [actual_dyadic_duplicate_consistency, actual_all_horizons_dyadic_control_ae]
    with x hdup hctrl
  intro s
  obtain ⟨T, hT⟩ := exists_nat_ge (s : ℝ)
  exact floorApproximants_cauchy x hdup T s hT (hctrl T)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
