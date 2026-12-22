module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicApproximants

/-!
Private deterministic density and uniqueness bridge. The literal dyadic
floor times approach every nonnegative real time from below. Consequently
two continuous real-valued functions agreeing at every enumerated dyadic
time agree everywhere. No random continuous path or law is assumed.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private def dyadicFloorTime (s : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  dyadicTime (Nat.pair n (dyadicFloorIndex s n))

private theorem dyadicFloorTime_dist_lt (s : ℝ≥0) (n : ℕ) :
    dist (dyadicFloorTime s n) s < 1 / (2 : ℝ)^n := by
  have hp : 0 < (2 : ℝ)^n := pow_pos (by norm_num) n
  have hlo : (dyadicFloorIndex s n : ℝ) ≤ (s : ℝ)*(2 : ℝ)^n :=
    Nat.floor_le (mul_nonneg s.property hp.le)
  have hhi : (s : ℝ)*(2 : ℝ)^n < (dyadicFloorIndex s n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcoord : (dyadicFloorTime s n : ℝ) =
      (dyadicFloorIndex s n : ℝ) / (2 : ℝ)^n := by
    simp only [dyadicFloorTime, dyadicTime_pair, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hlower : (dyadicFloorIndex s n : ℝ) / (2 : ℝ)^n ≤ (s : ℝ) :=
    (div_le_iff₀ hp).mpr hlo
  have hupper : (s : ℝ) < ((dyadicFloorIndex s n : ℝ) + 1) / (2 : ℝ)^n :=
    (lt_div_iff₀ hp).mpr hhi
  rw [add_div] at hupper
  rw [NNReal.dist_eq, hcoord, abs_of_nonpos (sub_nonpos.mpr hlower)]
  linarith

private theorem dyadicFloorTime_tendsto (s : ℝ≥0) :
    Tendsto (fun n : ℕ => dyadicFloorTime s n) atTop (𝓝 s) := by
  have hz : Tendsto (fun n : ℕ => 1 / (2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
  exact (dyadicFloorTime_dist_lt s n).trans hn

private theorem continuous_dyadic_extension_unique (f g : ℝ≥0 → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ i : ℕ, f (dyadicTime i) = g (dyadicTime i)) : f = g := by
  funext s
  have hfs : ContinuousAt f s := hf.continuousAt
  have hgs : ContinuousAt g s := hg.continuousAt
  have hflim : Tendsto (fun n : ℕ => f (dyadicFloorTime s n)) atTop (𝓝 (f s)) :=
    hfs.tendsto.comp (dyadicFloorTime_tendsto s)
  have hglim : Tendsto (fun n : ℕ => g (dyadicFloorTime s n)) atTop (𝓝 (g s)) :=
    hgs.tendsto.comp (dyadicFloorTime_tendsto s)
  have he : (fun n : ℕ => f (dyadicFloorTime s n)) =
      fun n : ℕ => g (dyadicFloorTime s n) := by
    funext n
    exact heq (Nat.pair n (dyadicFloorIndex s n))
  rw [he] at hflim
  exact tendsto_nhds_unique hflim hglim

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
