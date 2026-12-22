module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicApproximants

/-!
Private cross-time mesh control. Times at distance less than one mesh have
floor indices differing by at most one. At the upper endpoint T the
smaller index, whenever the indices differ, is strictly below T*2^n;
therefore the already proved adjacent estimate covers the whole closed
interval. No continuity or uniform-limit theorem is assumed here.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem dyadicFloorIndex_nearby (s t : ℝ≥0) (n : ℕ)
    (hst : |(s : ℝ) - (t : ℝ)| < 1 / (2 : ℝ)^n) :
    dyadicFloorIndex s n = dyadicFloorIndex t n ∨
      dyadicFloorIndex s n = dyadicFloorIndex t n + 1 ∨
      dyadicFloorIndex t n = dyadicFloorIndex s n + 1 := by
  have hp : 0 < (2 : ℝ)^n := pow_pos (by norm_num) n
  have hscaled : |(s : ℝ)*(2 : ℝ)^n - (t : ℝ)*(2 : ℝ)^n| < 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos hp]
    exact (lt_div_iff₀ hp).mp hst
  have hslo : (dyadicFloorIndex s n : ℝ) ≤ (s : ℝ)*(2 : ℝ)^n :=
    Nat.floor_le (mul_nonneg s.property hp.le)
  have htlo : (dyadicFloorIndex t n : ℝ) ≤ (t : ℝ)*(2 : ℝ)^n :=
    Nat.floor_le (mul_nonneg t.property hp.le)
  have hshi : (s : ℝ)*(2 : ℝ)^n < (dyadicFloorIndex s n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hthi : (t : ℝ)*(2 : ℝ)^n < (dyadicFloorIndex t n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have habR : (dyadicFloorIndex s n : ℝ) < (dyadicFloorIndex t n : ℝ) + 2 := by
    have h := (abs_lt.mp hscaled).2
    linarith
  have hbaR : (dyadicFloorIndex t n : ℝ) < (dyadicFloorIndex s n : ℝ) + 2 := by
    have h := (abs_lt.mp hscaled).1
    linarith
  have hab : dyadicFloorIndex s n < dyadicFloorIndex t n + 2 := by exact_mod_cast habR
  have hba : dyadicFloorIndex t n < dyadicFloorIndex s n + 2 := by exact_mod_cast hbaR
  omega

private theorem floorApproximant_cross_time_bound (x : ℕ → ℝ) (T n : ℕ)
    (s t : ℝ≥0) (hs : (s : ℝ) ≤ (T : ℝ)) (ht : (t : ℝ) ≤ (T : ℝ))
    (hst : |(s : ℝ) - (t : ℝ)| < 1 / (2 : ℝ)^n)
    (hadj : ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n) :
    dist (floorApproximant x s n) (floorApproximant x t n) ≤ dyadicRadius n := by
  have hsidx := dyadicFloorIndex_horizon s T n hs
  have htidx := dyadicFloorIndex_horizon t T n ht
  change dist (x (Nat.pair n (dyadicFloorIndex s n)))
    (x (Nat.pair n (dyadicFloorIndex t n))) ≤ dyadicRadius n
  rcases dyadicFloorIndex_nearby s t n hst with heq | hsucc | hsucc
  · rw [heq, dist_self]
    exact (dyadicRadius_pos n).le
  · rw [hsucc, dist_eq_norm]
    exact hadj (dyadicFloorIndex t n) (by omega)
  · rw [hsucc, dist_comm, dist_eq_norm]
    exact hadj (dyadicFloorIndex s n) (by omega)

private theorem floorApproximants_eventual_cross_time_bound (x : ℕ → ℝ) (T : ℕ)
    (hctrl : ∀ᶠ n in atTop, ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n) :
    ∀ᶠ n in atTop, ∀ s t : ℝ≥0,
      (s : ℝ) ≤ (T : ℝ) → (t : ℝ) ≤ (T : ℝ) →
      |(s : ℝ) - (t : ℝ)| < 1 / (2 : ℝ)^n →
      dist (floorApproximant x s n) (floorApproximant x t n) ≤ dyadicRadius n := by
  filter_upwards [hctrl] with n hn
  intro s t hs ht hst
  exact floorApproximant_cross_time_bound x T n s t hs ht hst hn

private theorem actual_all_horizons_cross_time_control_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∀ T : ℕ, ∀ᶠ n in atTop,
      ∀ s t : ℝ≥0, (s : ℝ) ≤ (T : ℝ) → (t : ℝ) ≤ (T : ℝ) →
      |(s : ℝ) - (t : ℝ)| < 1 / (2 : ℝ)^n →
      dist (floorApproximant x s n) (floorApproximant x t n) ≤ dyadicRadius n := by
  filter_upwards [actual_all_horizons_dyadic_control_ae] with x hx
  intro T
  exact floorApproximants_eventual_cross_time_bound x T (hx T)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
