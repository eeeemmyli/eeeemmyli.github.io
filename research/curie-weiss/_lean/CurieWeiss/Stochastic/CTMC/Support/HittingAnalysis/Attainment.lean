module

import all CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeClockInf
import all CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtClock
import all CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockStrictMono
import all CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStoppedStateAt

/-!
Private pointwise finite-hit attainment and post-hit absorption.
The hypotheses do not assert almost-sure hitting or finite expectation.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal

namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem finite_hit_has_discrete_hit (p : Parameters) (ω : Sample p)
    (hfinite : firstHittingTime p ω < ∞) :
    ∃ n : ℕ, ω.val.1 n = targetState p := by
  classical
  by_contra hnone
  have hn : ∀ n : ℕ, ω.val.1 n ≠ targetState p := by
    simpa only [not_exists] using hnone
  have htop : firstHittingTime p ω = ∞ := by
    rw [firstHittingTime_clockInf]
    simp [hn]
  exact (ne_of_lt hfinite) htop

private theorem first_hit_eq_clock_find (p : Parameters) (ω : Sample p)
    (hex : ∃ n : ℕ, ω.val.1 n = targetState p) :
    firstHittingTime p ω =
      ENNReal.ofReal (clockSum p ω.val (Nat.find hex)) := by
  classical
  rw [firstHittingTime_clockInf]
  apply le_antisymm
  · exact iInf_le_of_le (Nat.find hex)
      (iInf_le_of_le (Nat.find_spec hex) le_rfl)
  · apply le_iInf
    intro n
    apply le_iInf
    intro hn
    exact ENNReal.ofReal_le_ofReal
      ((sampleClock_strictMono p ω).monotone (Nat.find_min' hex hn))

private theorem first_hit_attained (p : Parameters) (ω : Sample p)
    (hfinite : firstHittingTime p ω < ∞) :
    stateAt p ω (firstHittingTime p ω).toNNReal = targetState p := by
  classical
  have hex := finite_hit_has_discrete_hit p ω hfinite
  let n : ℕ := Nat.find hex
  let t : ℝ≥0 := ⟨clockSum p ω.val n, sampleClock_nonneg p ω n⟩
  have hclock : firstHittingTime p ω = ENNReal.ofReal (clockSum p ω.val n) :=
    first_hit_eq_clock_find p ω hex
  have ht : firstHittingTime p ω = (t : ℝ≥0∞) := by
    rw [hclock]
    exact (ENNReal.ofReal_coe_nnreal (p := t))
  have htime : (firstHittingTime p ω).toNNReal = t := by
    rw [ht, ENNReal.toNNReal_coe]
  rw [htime]
  exact (stateAt_clock p ω n).trans (Nat.find_spec hex)

private theorem stoppedStateAt_after (p : Parameters) (ω : Sample p) (t : ℝ≥0)
    (h : firstHittingTime p ω ≤ (t : ℝ≥0∞)) :
    stoppedStateAt p ω t = targetState p := by
  have hfinite : firstHittingTime p ω < ∞ :=
    lt_of_le_of_lt h ENNReal.coe_lt_top
  unfold stoppedStateAt
  rw [min_eq_right h]
  exact first_hit_attained p ω hfinite

end
end CurieWeiss.Stochastic.CTMC
