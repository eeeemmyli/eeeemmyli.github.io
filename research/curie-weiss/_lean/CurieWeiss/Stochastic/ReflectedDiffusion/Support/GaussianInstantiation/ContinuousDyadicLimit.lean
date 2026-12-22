module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicUniformLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.CrossTimeControl

/-!
Private continuous-extension existence for the actual dyadic sequence.
Continuity uses the two uniform tails and the same-mesh cross-time bound;
it does not assume that the discontinuous floor approximants are continuous.
There is no public Brownian model, fallback path or claim of joint law
identification at nondyadic times in this module.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem continuous_of_floorApproximant_tails (x : ℕ → ℝ) (f : ℝ≥0 → ℝ)
    (htail : ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℝ≥0,
      (s : ℝ) ≤ (T : ℝ) → dist (floorApproximant x s n) (f s) ≤
        dyadicRadiusBase^n / (1 - dyadicRadiusBase))
    (hctrl : ∀ T : ℕ, ∀ᶠ n in atTop, ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨T, hT⟩ := exists_nat_ge ((s : ℝ) + 1)
  have hsT : (s : ℝ) ≤ (T : ℝ) := by linarith
  obtain ⟨N, hN⟩ := htail T
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hctrl T)
  have hp : Tendsto (fun n : ℕ => dyadicRadiusBase^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one dyadicRadiusBase_pos.le dyadicRadiusBase_lt_one
  have hq : Tendsto (fun n : ℕ => dyadicRadiusBase^n / (1-dyadicRadiusBase))
      atTop (𝓝 0) := by simpa only [zero_div] using hp.div_const (1-dyadicRadiusBase)
  have hm : Tendsto (fun n : ℕ =>
      2 * (dyadicRadiusBase^n / (1-dyadicRadiusBase)) + dyadicRadiusBase^n)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hq.const_mul 2).add hp
  have he : ∀ᶠ n : ℕ in atTop,
      2 * (dyadicRadiusBase^n / (1-dyadicRadiusBase)) + dyadicRadiusBase^n < ε :=
    hm.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop (max N K)).and he).exists
  have hnN : N ≤ n := (le_max_left N K).trans hn
  have hnK : K ≤ n := (le_max_right N K).trans hn
  have hmeshpos : 0 < 1 / (2 : ℝ)^n := one_div_pos.mpr (pow_pos (by norm_num) n)
  refine ⟨min 1 (1 / (2 : ℝ)^n), lt_min (by norm_num) hmeshpos, ?_⟩
  intro t ht
  have htabs : |(t : ℝ)-(s : ℝ)| < min 1 (1 / (2 : ℝ)^n) := by
    simpa only [NNReal.dist_eq] using ht
  have htone : |(t : ℝ)-(s : ℝ)| < 1 := htabs.trans_le (min_le_left _ _)
  have htmesh : |(t : ℝ)-(s : ℝ)| < 1 / (2 : ℝ)^n := htabs.trans_le (min_le_right _ _)
  have htT : (t : ℝ) ≤ (T : ℝ) := by
    have htupper := (abs_lt.mp htone).2
    linarith
  have hleft : dist (f t) (floorApproximant x t n) ≤
      dyadicRadiusBase^n / (1-dyadicRadiusBase) := by
    simpa only [dist_comm] using hN n hnN t htT
  have hright := hN n hnN s hsT
  have hmiddle := floorApproximant_cross_time_bound x T n t s htT hsT htmesh (hK n hnK)
  calc
    dist (f t) (f s) ≤ dist (f t) (floorApproximant x t n) +
        dist (floorApproximant x t n) (f s) := dist_triangle _ _ _
    _ ≤ dist (f t) (floorApproximant x t n) +
        (dist (floorApproximant x t n) (floorApproximant x s n) +
          dist (floorApproximant x s n) (f s)) := add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ dyadicRadiusBase^n / (1-dyadicRadiusBase) +
        (dyadicRadius n + dyadicRadiusBase^n / (1-dyadicRadiusBase)) :=
      add_le_add hleft (add_le_add hmiddle hright)
    _ = 2 * (dyadicRadiusBase^n / (1-dyadicRadiusBase)) + dyadicRadiusBase^n := by
      dsimp only [dyadicRadius]
      ring
    _ < ε := hsmall

private theorem floorApproximant_at_dyadic (x : ℕ → ℝ)
    (hdup : ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j) (a b k : ℕ) :
    floorApproximant x (dyadicTime (Nat.pair a b)) (a+k) = x (Nat.pair a b) := by
  have hp : (2 : ℝ)^a ≠ 0 := pow_ne_zero a (by norm_num)
  have hscale : (dyadicTime (Nat.pair a b) : ℝ) * (2 : ℝ)^(a+k) =
      ((b * 2^k : ℕ) : ℝ) := by
    simp only [dyadicTime_pair, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp [hp] <;> ring
  have hfloor : dyadicFloorIndex (dyadicTime (Nat.pair a b)) (a+k) = b * 2^k := by
    change ⌊(dyadicTime (Nat.pair a b) : ℝ) * (2 : ℝ)^(a+k)⌋₊ = _
    rw [hscale, Nat.floor_natCast]
  change x (Nat.pair (a+k) (dyadicFloorIndex (dyadicTime (Nat.pair a b)) (a+k))) = _
  rw [hfloor]
  apply hdup
  apply NNReal.eq
  simp only [dyadicTime_pair, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have hk : (2 : ℝ)^k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hp, hk] <;> push_cast <;> ring

private theorem floorApproximant_limit_agrees (x : ℕ → ℝ) (f : ℝ≥0 → ℝ)
    (hdup : ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j)
    (hf : ∀ s : ℝ≥0, Tendsto (fun n : ℕ => floorApproximant x s n) atTop (𝓝 (f s))) :
    ∀ i : ℕ, f (dyadicTime i) = x i := by
  intro i
  obtain ⟨⟨a, b⟩, rfl⟩ := Nat.pairEquiv.surjective i
  have hs := (hf (dyadicTime (Nat.pair a b))).comp (tendsto_add_atTop_nat a)
  have he : (fun k : ℕ => floorApproximant x (dyadicTime (Nat.pair a b)) (k+a)) =
      fun _ : ℕ => x (Nat.pair a b) := by
    funext k
    rw [Nat.add_comm k a]
    exact floorApproximant_at_dyadic x hdup a b k
  change Tendsto (fun k : ℕ => floorApproximant x (dyadicTime (Nat.pair a b)) (k+a))
    atTop (𝓝 (f (dyadicTime (Nat.pair a b)))) at hs
  rw [he] at hs
  exact tendsto_nhds_unique hs tendsto_const_nhds

private theorem actual_continuous_dyadic_extension_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∃ f : ℝ≥0 → ℝ,
      Continuous f ∧ (∀ i : ℕ, f (dyadicTime i) = x i) ∧
      (∀ s : ℝ≥0, Tendsto (fun n : ℕ => floorApproximant x s n) atTop (𝓝 (f s))) ∧
      (∀ T : ℕ, TendstoUniformlyOn (fun n : ℕ => fun s : ℝ≥0 => floorApproximant x s n)
        f atTop (Icc 0 (T : ℝ≥0))) := by
  filter_upwards [actual_dyadic_duplicate_consistency, actual_all_horizons_dyadic_control_ae]
    with x hdup hctrl
  obtain ⟨f, hf, htail, hunif⟩ := floorApproximants_uniform_limit x hdup hctrl
  exact ⟨f, continuous_of_floorApproximant_tails x f htail hctrl,
    floorApproximant_limit_agrees x f hdup hf, hf, hunif⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
