module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicApproximants
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
Private uniform-on-compact limit bridge for the actual dyadic coordinates.
The limit is obtained from the already established Cauchy property. Its
existence is proved, not assumed or supplied by a fallback definition.
The same eventual adjacent estimate gives the uniform geometric tail.
Floor approximants are not continuous; this module does not claim that
uniform convergence alone proves continuity of the limit.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private theorem floorApproximants_uniform_limit (x : ℕ → ℝ)
    (hdup : ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j)
    (hctrl : ∀ T : ℕ, ∀ᶠ n in atTop, ∀ k : ℕ, k < T*2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n) :
    ∃ f : ℝ≥0 → ℝ,
      (∀ s : ℝ≥0, Tendsto (fun n : ℕ => floorApproximant x s n) atTop (𝓝 (f s))) ∧
      (∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℝ≥0,
        (s : ℝ) ≤ (T : ℝ) →
        dist (floorApproximant x s n) (f s) ≤
          dyadicRadiusBase^n / (1 - dyadicRadiusBase)) ∧
      (∀ T : ℕ, TendstoUniformlyOn (fun n : ℕ => fun s : ℝ≥0 => floorApproximant x s n)
        f atTop (Icc 0 (T : ℝ≥0))) := by
  have hC : ∀ s : ℝ≥0, CauchySeq (fun n : ℕ => floorApproximant x s n) := by
    intro s
    obtain ⟨T, hT⟩ := exists_nat_ge (s : ℝ)
    exact floorApproximants_cauchy x hdup T s hT (hctrl T)
  choose f hf using fun s : ℝ≥0 => cauchySeq_tendsto_of_complete (hC s)
  have htail : ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℝ≥0,
      (s : ℝ) ≤ (T : ℝ) →
      dist (floorApproximant x s n) (f s) ≤
        dyadicRadiusBase^n / (1 - dyadicRadiusBase) := by
    intro T
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hctrl T)
    refine ⟨N, ?_⟩
    intro n hn s hs
    have hshift : Tendsto (fun k : ℕ => floorApproximant x s (k+n))
        atTop (𝓝 (f s)) := (hf s).comp (tendsto_add_atTop_nat n)
    have hstep : ∀ k : ℕ,
        dist (floorApproximant x s (k+n)) (floorApproximant x s ((k+1)+n)) ≤
          dyadicRadiusBase^n * dyadicRadiusBase^k := by
      intro k
      have ha := floorApproximant_increment_bound x hdup T s hs (k+n)
        (hN ((k+n)+1) (by omega))
      have hb := ha.trans (dyadicRadius_succ_le (k+n))
      have hindex : (k+1)+n = (k+n)+1 := by omega
      rw [hindex]
      calc
        _ ≤ dyadicRadiusBase^(k+n) := hb
        _ = dyadicRadiusBase^n * dyadicRadiusBase^k := by rw [pow_add, mul_comm]
    have hh := dist_le_of_le_geometric_of_tendsto₀
      (r := dyadicRadiusBase) (C := dyadicRadiusBase^n)
      (f := fun k : ℕ => floorApproximant x s (k+n))
      dyadicRadiusBase_lt_one hstep hshift
    simpa only [Nat.zero_add] using hh
  refine ⟨f, hf, htail, ?_⟩
  intro T
  obtain ⟨N, hN⟩ := htail T
  have hz : Tendsto (fun n : ℕ => dyadicRadiusBase^n / (1 - dyadicRadiusBase))
      atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one dyadicRadiusBase_pos.le
        dyadicRadiusBase_lt_one).div_const (1 - dyadicRadiusBase)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : ∀ᶠ n : ℕ in atTop,
      dyadicRadiusBase^n / (1 - dyadicRadiusBase) < ε :=
    hz.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop N, he] with n hn hεn
  intro s hs
  rw [dist_comm]
  exact (hN n hn s (by exact_mod_cast hs.2)).trans_lt hεn

private theorem actual_floorApproximants_uniform_limit_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, ∃ f : ℝ≥0 → ℝ,
      (∀ s : ℝ≥0, Tendsto (fun n : ℕ => floorApproximant x s n) atTop (𝓝 (f s))) ∧
      (∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℝ≥0,
        (s : ℝ) ≤ (T : ℝ) →
        dist (floorApproximant x s n) (f s) ≤
          dyadicRadiusBase^n / (1 - dyadicRadiusBase)) ∧
      (∀ T : ℕ, TendstoUniformlyOn (fun n : ℕ => fun s : ℝ≥0 => floorApproximant x s n)
        f atTop (Icc 0 (T : ℝ≥0))) := by
  filter_upwards [actual_dyadic_duplicate_consistency, actual_all_horizons_dyadic_control_ae]
    with x hdup hctrl
  exact floorApproximants_uniform_limit x hdup hctrl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
