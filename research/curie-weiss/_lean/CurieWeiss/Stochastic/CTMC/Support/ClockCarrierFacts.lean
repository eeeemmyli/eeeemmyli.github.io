module
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock

/-! Private measurable full-probability clock carrier facts; no path model defined. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem good_clock_set_measurable (p : Parameters) :
    MeasurableSet {ω : (ℕ → State p) × (ℕ → ℝ) |
      (∀ j : ℕ, 0 < ω.2 j) ∧
      ∀ M : ℕ, ∃ n : ℕ,
        (M : ℝ) < ∑ j ∈ Finset.range n, ω.2 j / exitRate p (ω.1 j)} := by
  simp_rw [setOf_and, setOf_forall, setOf_exists]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
  · exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (renewal_measurable p n)

private theorem driving_unbounded_clock (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂drivingLaw p start,
      (∀ j : ℕ, 0 < ω.2 j) ∧
      ∀ M : ℕ, ∃ n : ℕ,
        (M : ℝ) < ∑ j ∈ Finset.range n, ω.2 j / exitRate p (ω.1 j) := by
  filter_upwards [driving_clock_good p start] with ω hω
  refine ⟨hω.1, ?_⟩
  intro M
  exact (hω.2.2.eventually (eventually_gt_atTop (M : ℝ))).exists

private theorem renewal_interval_existsUnique (S : ℕ → ℝ) (h0 : S 0 = 0)
    (hm : StrictMono S) (hd : Tendsto S atTop atTop) (t : ℝ) (ht : 0 ≤ t) :
    ∃! n : ℕ, S n ≤ t ∧ t < S (n + 1) := by
  obtain ⟨n, _, hn, hnext⟩ := hd.exists_le_lt_succ (a := 0) (x := t) (by simpa [h0] using ht)
  refine ⟨n, ⟨hn, hnext⟩, ?_⟩
  intro m hmcover
  by_contra hne
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · have hs := hm.monotone (show m + 1 ≤ n by omega)
    linarith [hmcover.2]
  · have hs := hm.monotone (show n + 1 ≤ m by omega)
    linarith [hmcover.1]

private theorem least_clock_interval (S : ℕ → ℝ) (h0 : S 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) (h : ∃ n : ℕ, t < S (n + 1)) :
    S (Nat.find h) ≤ t ∧ t < S (Nat.find h + 1) := by
  refine ⟨?_, Nat.find_spec h⟩
  by_cases hn : Nat.find h = 0
  · simpa [hn, h0] using ht
  · have hidx : Nat.find h - 1 + 1 = Nat.find h := by omega
    have hmin := Nat.find_min h (m := Nat.find h - 1) (by omega)
    rw [hidx] at hmin
    exact le_of_not_gt hmin

end
end CurieWeiss.Stochastic.CTMC
