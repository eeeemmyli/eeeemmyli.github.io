module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.HoldingTimes
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAt

/-! Private actual path comparison before the second jump. No Markov-property assumption. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem stateAt_before_second_clock (p : Parameters) (ω : Sample p) (t : ℝ≥0)
    (ht : (t:ℝ) < clockSum p ω.val 2) :
    stateAt p ω t = if (t:ℝ) < clockSum p ω.val 1 then ω.val.1 0 else ω.val.1 1 := by
  by_cases hfirst : (t:ℝ) < clockSum p ω.val 1
  · have hindex : clockIndex p ω t = 0 := by
      apply (clockIndex_characterization p ω t 0).mpr
      exact ⟨by simpa [clockSum] using t.property, hfirst⟩
    simp [stateAt, hindex, hfirst]
  · have hindex : clockIndex p ω t = 1 := by
      apply (clockIndex_characterization p ω t 1).mpr
      exact ⟨le_of_not_gt hfirst, ht⟩
    simp [stateAt, hindex, hfirst]

private theorem one_jump_test_error (p : Parameters) (start : State p)
    (f : State p → ℝ) (B : ℝ) (hB : ∀ i, |f i| ≤ B) (t : ℝ≥0) :
    ∀ᵐ ω ∂sampleLaw p start,
      |f (stateAt p ω t) - (if (t:ℝ) < clockSum p ω.val 1 then f start else f (ω.val.1 1))| ≤
        if clockSum p ω.val 2 ≤ (t:ℝ) then 2*B else 0 := by
  filter_upwards [sample_initial_ae p start] with ω hzero
  by_cases hsecond : clockSum p ω.val 2 ≤ (t:ℝ)
  · rw [if_pos hsecond]
    have hother : |if (t:ℝ) < clockSum p ω.val 1 then f start else f (ω.val.1 1)| ≤ B := by
      split_ifs <;> apply hB
    exact (abs_sub _ _).trans (by linarith [hB (stateAt p ω t)])
  · rw [if_neg hsecond]
    have hstate := stateAt_before_second_clock p ω t (lt_of_not_ge hsecond)
    rw [hstate]
    split_ifs <;> simp [hzero]

end
end CurieWeiss.Stochastic.CTMC
