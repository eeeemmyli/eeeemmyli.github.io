module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicBadEvents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
Private actual dyadic summability at exponent 1/8. The scalar definitions
q=sqrt(1/2), b=sqrt(sqrt(q)) satisfy b^8=1/2. The radius is b^n;
actual bad-event probabilities decay as q^n on every integer horizon.
First Borel--Cantelli needs no independent-increment assumption. No
continuous modification or Brownian-process interface is introduced.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private def dyadicTailRatio : ℝ := Real.sqrt (1/2 : ℝ)
private def dyadicRadiusBase : ℝ := Real.sqrt (Real.sqrt dyadicTailRatio)
private def dyadicRadius (n : ℕ) : ℝ := dyadicRadiusBase ^ n

private theorem dyadicTailRatio_pos : 0 < dyadicTailRatio := Real.sqrt_pos.mpr (by norm_num)
private theorem dyadicTailRatio_sq : dyadicTailRatio ^ 2 = (1/2 : ℝ) :=
  Real.sq_sqrt (by norm_num)
private theorem dyadicTailRatio_lt_one : dyadicTailRatio < 1 := by
  nlinarith [dyadicTailRatio_pos, dyadicTailRatio_sq]
private theorem dyadicRadiusBase_pos : 0 < dyadicRadiusBase :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr dyadicTailRatio_pos)

private theorem dyadicRadiusBase_fourth : dyadicRadiusBase ^ (4 : ℕ) = dyadicTailRatio := by
  have h1 : dyadicRadiusBase ^ 2 = Real.sqrt dyadicTailRatio :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt dyadicTailRatio) ^ 2 = dyadicTailRatio :=
    Real.sq_sqrt dyadicTailRatio_pos.le
  calc
    _ = (dyadicRadiusBase ^ 2) ^ 2 := by ring
    _ = _ := by rw [h1, h2]

private theorem dyadicRadiusBase_eighth : dyadicRadiusBase ^ (8 : ℕ) = (1/2 : ℝ) := by
  calc
    _ = (dyadicRadiusBase ^ 4) ^ 2 := by ring
    _ = _ := by rw [dyadicRadiusBase_fourth, dyadicTailRatio_sq]

private theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := pow_pos dyadicRadiusBase_pos n
private theorem dyadicRadius_fourth (n : ℕ) : dyadicRadius n ^ (4 : ℕ) = dyadicTailRatio ^ n := by
  change (dyadicRadiusBase ^ n) ^ (4 : ℕ) = _
  calc
    _ = dyadicRadiusBase ^ (n*4) := (pow_mul _ _ _).symm
    _ = dyadicRadiusBase ^ (4*n) := by rw [Nat.mul_comm]
    _ = (dyadicRadiusBase ^ 4) ^ n := pow_mul _ _ _
    _ = _ := by rw [dyadicRadiusBase_fourth]

private theorem dyadicRadiusBase_lt_one : dyadicRadiusBase < 1 := by
  by_contra h
  have hle : 1 ≤ dyadicRadiusBase := le_of_not_gt h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hle 4
  rw [one_pow, dyadicRadiusBase_fourth] at hp
  exact (not_le_of_gt dyadicTailRatio_lt_one) hp

private theorem dyadicRadius_summable : Summable dyadicRadius := by
  change Summable (fun n : ℕ => dyadicRadiusBase ^ n)
  exact summable_geometric_of_lt_one dyadicRadiusBase_pos.le dyadicRadiusBase_lt_one

private theorem dyadic_scalar_decay (n : ℕ) :
    (2 : ℝ)^n * (1 / (2 : ℝ)^n)^2 / dyadicTailRatio^n = dyadicTailRatio^n := by
  let D : ℝ := (2 : ℝ)^n
  let Q : ℝ := dyadicTailRatio^n
  have hD : D ≠ 0 := pow_ne_zero n (by norm_num)
  have hQ : Q ≠ 0 := (pow_pos dyadicTailRatio_pos n).ne'
  have hbase : (2 : ℝ) * dyadicTailRatio * dyadicTailRatio = 1 := by nlinarith [dyadicTailRatio_sq]
  have hprod : D * Q * Q = 1 := by
    calc
      _ = ((2 : ℝ) * dyadicTailRatio * dyadicTailRatio)^n := by simp only [D, Q, mul_pow]
      _ = 1 := by rw [hbase, one_pow]
  have hInv : 1 / D = Q * Q := by
    apply (div_eq_iff hD).mpr
    calc
      1 = D * Q * Q := hprod.symm
      _ = Q * Q * D := by ring
  have hcancel : D * (1/D)^2 = 1/D := by field_simp [hD] <;> ring
  change D * (1/D)^2 / Q = Q
  rw [hcancel, hInv]
  exact mul_div_cancel_right₀ Q hQ

private theorem dyadic_union_scalar (T n : ℕ) :
    ((T * 2^n : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (standardFourthConstant * (1 / (2 : ℝ)^n)^2) /
        ENNReal.ofReal (dyadicRadius n ^ (4 : ℕ))) =
      ENNReal.ofReal ((T : ℝ) * standardFourthConstant * dyadicTailRatio^n) := by
  rw [← ENNReal.ofReal_natCast (T * 2^n),
    ← ENNReal.ofReal_div_of_pos (pow_pos (dyadicRadius_pos n) 4),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (T * 2^n))]
  congr 1
  rw [dyadicRadius_fourth]
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (T : ℝ) * standardFourthConstant *
        ((2 : ℝ)^n * (1 / (2 : ℝ)^n)^2 / dyadicTailRatio^n) := by ring
    _ = _ := by rw [dyadic_scalar_decay]

private theorem actual_dyadic_geometric_bound (T n : ℕ) :
    gaussianSequenceLaw dyadicTime (dyadicBadEvent T n (dyadicRadius n)) ≤
      ENNReal.ofReal ((T : ℝ) * standardFourthConstant * dyadicTailRatio^n) :=
  (actual_dyadic_bad_union_bound T n (dyadicRadius n) (dyadicRadius_pos n)).trans_eq
    (dyadic_union_scalar T n)

private theorem actual_dyadic_bad_probabilities_summable (T : ℕ) :
    (∑' n : ℕ, gaussianSequenceLaw dyadicTime (dyadicBadEvent T n (dyadicRadius n))) < ∞ := by
  have hK : 0 ≤ (T : ℝ) * standardFourthConstant :=
    mul_nonneg (Nat.cast_nonneg T) standardFourthConstant_nonneg
  have hs : (∑' n : ℕ, ENNReal.ofReal ((T : ℝ) * standardFourthConstant * dyadicTailRatio^n)) =
      ENNReal.ofReal ((T : ℝ) * standardFourthConstant) * (1-ENNReal.ofReal dyadicTailRatio)⁻¹ := by
    simp_rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow dyadicTailRatio_pos.le]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hq : ENNReal.ofReal dyadicTailRatio < 1 := ENNReal.ofReal_lt_one.mpr dyadicTailRatio_lt_one
  have hi : (1-ENNReal.ofReal dyadicTailRatio)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne'
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (actual_dyadic_geometric_bound T))
  rw [hs]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi).lt_top

private theorem actual_dyadic_adjacent_control_ae (T : ℕ) :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∀ᶠ n in atTop,
      ∀ k : ℕ, k < T*2^n →
        ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n := by
  have h := ae_eventually_notMem (μ := gaussianSequenceLaw dyadicTime)
    (s := fun n => dyadicBadEvent T n (dyadicRadius n))
    (actual_dyadic_bad_probabilities_summable T).ne
  filter_upwards [h] with x hx
  filter_upwards [hx] with n hn
  intro k hk
  apply le_of_not_gt
  intro hbad
  apply hn
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hk, hbad⟩⟩

private theorem actual_all_horizons_dyadic_control_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∀ T : ℕ, ∀ᶠ n in atTop,
      ∀ k : ℕ, k < T*2^n →
        ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n :=
  ae_all_iff.mpr actual_dyadic_adjacent_control_ae

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
