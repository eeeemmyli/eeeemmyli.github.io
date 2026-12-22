module

import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAt
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockStrictMono
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockNonneg
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtRightContinuous
import Mathlib.Topology.Order.Cadlag

                                                                                                
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped Topology NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem stateAt_left_interval (p : Parameters) (ω : Sample p) (t : ℝ≥0)
    (ht : 0 < t) : ∃ k : ℕ, clockSum p ω.val k < (t : ℝ) ∧
      (t : ℝ) ≤ clockSum p ω.val (k+1) := by
  let n := clockIndex p ω t
  have hi := (clockIndex_characterization p ω t n).mp rfl
  by_cases hl : clockSum p ω.val n < (t : ℝ)
  · exact ⟨n, hl, hi.2.le⟩
  · have he : clockSum p ω.val n = (t : ℝ) := le_antisymm hi.1 (le_of_not_gt hl)
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
      have ht' : (0:ℝ) < (t:ℝ) := ht
      rw [hn0] at he
      simp [clockSum] at he
      linarith
    refine ⟨n-1, ?_, ?_⟩
    · rw [← he]
      exact sampleClock_strictMono p ω (by omega : n-1 < n)
    · have hsucc : n-1+1 = n := by omega
      rw [hsucc, he]

private theorem stateAt_has_left_limit_pos (p : Parameters) (ω : Sample p) (t : ℝ≥0)
    (ht : 0 < t) : ∃ s : State p, Tendsto (stateAt p ω) (𝓝[<] t) (𝓝 s) := by
  obtain ⟨k, hlow, hupp⟩ := stateAt_left_interval p ω t ht
  let u : ℝ≥0 := ⟨clockSum p ω.val k, sampleClock_nonneg p ω k⟩
  have hut : u < t := hlow
  have he : ∀ᶠ v in 𝓝[<] t, stateAt p ω v = ω.val.1 k := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hut).filter_mono nhdsWithin_le_nhds] with v hv huv
    have hvindex : clockIndex p ω v = k := by
      apply (clockIndex_characterization p ω v k).mpr
      constructor
      · exact (show clockSum p ω.val k < (v:ℝ) from huv).le
      · exact lt_of_lt_of_le (show (v:ℝ) < (t:ℝ) from hv) hupp
    simp [stateAt, hvindex]
  exact ⟨ω.val.1 k, (tendsto_congr' he).mpr tendsto_const_nhds⟩

private theorem stateAt_has_left_limit (p : Parameters) (ω : Sample p) (t : ℝ≥0) :
    ∃ s : State p, Tendsto (stateAt p ω) (𝓝[<] t) (𝓝 s) := by
  by_cases ht : 0 < t
  · exact stateAt_has_left_limit_pos p ω t ht
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    refine ⟨stateAt p ω 0, ?_⟩
    have he : (Iio (0:ℝ≥0)) = ∅ := by ext x; simp
    simp only [nhdsWithin, he, Filter.principal_empty, inf_bot_eq]
    exact tendsto_bot

private theorem stateAt_cadlag (p : Parameters) (ω : Sample p) : IsCadlag (stateAt p ω) := by
  constructor
  · intro t
    exact (stateAt_rightContinuous p ω t).mono Ioi_subset_Ici_self
  · intro t
    exact stateAt_has_left_limit p ω t

end
end CurieWeiss.Stochastic.CTMC
