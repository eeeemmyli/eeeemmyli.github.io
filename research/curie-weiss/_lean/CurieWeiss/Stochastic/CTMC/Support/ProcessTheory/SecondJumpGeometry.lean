module

import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSample
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockSum

/-! Actual deterministic two-jump clock bound; candidate awaiting sole compiler. -/
set_option autoImplicit false
open CurieWeiss.Physical
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem second_clock_lower_bound (p : Parameters) (ω : Sample p) :
    (ω.val.2 0 + ω.val.2 1)/(p.N : ℝ) ≤ clockSum p ω.val 2 := by
  have h := renewal_sum_lower_bound p ω.val.1 ω.val.2
    (fun n => (ω.property.1 n).le) 2
  simpa [clockSum, Finset.sum_range_succ] using h

private theorem second_clock_small_marks (p : Parameters) (ω : Sample p) (t : ℝ)
    (ht : clockSum p ω.val 2 ≤ t) :
    ω.val.2 0 ≤ (p.N : ℝ)*t ∧ ω.val.2 1 ≤ (p.N : ℝ)*t := by
  have hN : (0:ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hsum : ω.val.2 0 + ω.val.2 1 ≤ t*(p.N : ℝ) :=
    (div_le_iff₀ hN).mp (le_trans (second_clock_lower_bound p ω) ht)
  have h0 := ω.property.1 0
  have h1 := ω.property.1 1
  constructor <;> nlinarith

end
end CurieWeiss.Stochastic.CTMC
