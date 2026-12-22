module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.GeometricHitting
import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.Attainment
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLawMap

/-!
Private actual-clock occupation representation up to the first discrete hit.
This module proves almost-sure finiteness and a pathwise nonnegative cost
identity. Integrability and the expectation/Green identity are NOT asserted.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem sample_discrete_hit_ae (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂sampleLaw p start, ∃ n : ℕ, ω.val.1 n = targetState p := by
  have hsk : ∀ᵐ y ∂(drivingLaw p start).map Prod.fst,
      ∃ n : ℕ, y n = targetState p := by
    simpa [drivingLaw] using skeleton_hits_target_ae p start
  have hraw := ae_of_ae_map measurable_fst.aemeasurable hsk
  have hs : ∀ᵐ ω ∂(sampleLaw p start).map (Subtype.val : Sample p → RawSample p),
      ∃ n : ℕ, ω.1 n = targetState p := by
    rw [sampleLaw_map]
    exact hraw
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hs

private theorem firstHittingTime_finite_ae (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂sampleLaw p start, firstHittingTime p ω < ∞ := by
  filter_upwards [sample_discrete_hit_ae p start] with ω hex
  rw [first_hit_eq_clock_find p ω hex]
  exact ENNReal.ofReal_lt_top

private def occupationTerm (p : Parameters) (ω : RawSample p) (j : ℕ) : ℝ≥0∞ := by
  classical
  exact if Preorder.frestrictLe j ω.1 ∈ avoidingPrefix p j then
    ENNReal.ofReal (ω.2 j / exitRate p (ω.1 j)) else 0

private theorem occupationTerm_measurable (p : Parameters) (j : ℕ) :
    Measurable (fun ω : RawSample p => occupationTerm p ω j) := by
  unfold occupationTerm
  apply Measurable.ite
  · exact (avoidingPrefix_measurable p j).preimage (by fun_prop)
  · have ha : Measurable (exitRate p) := measurable_of_countable _
    exact (((measurable_pi_apply j).comp measurable_snd).div
      (ha.comp ((measurable_pi_apply j).comp measurable_fst))).ennreal_ofReal
  · exact measurable_const

private theorem avoiding_before_first_discrete_hit (p : Parameters) (ω : Sample p)
    (hex : ∃ n : ℕ, ω.val.1 n = targetState p) (j : ℕ) :
    Preorder.frestrictLe j ω.val.1 ∈ avoidingPrefix p j ↔ j < Nat.find hex := by
  rw [avoidingPrefix_iff]
  constructor
  · intro h
    by_contra hnot
    exact h (Nat.find hex) (Nat.le_of_not_gt hnot) (Nat.find_spec hex)
  · intro hj k hk
    exact Nat.find_min hex (lt_of_le_of_lt hk hj)

private theorem occupation_at_finite_hit (p : Parameters) (ω : Sample p)
    (hex : ∃ n : ℕ, ω.val.1 n = targetState p) :
    firstHittingTime p ω = ∑' j : ℕ, occupationTerm p ω.val j := by
  classical
  rw [first_hit_eq_clock_find p ω hex]
  unfold clockSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun j hj =>
    div_nonneg (ω.property.1 j).le (exitRate_pos_le p (ω.val.1 j)).1.le)]
  have hfinite : (∑' j : ℕ, occupationTerm p ω.val j) =
      ∑ j ∈ Finset.range (Nat.find hex), occupationTerm p ω.val j := by
    apply tsum_eq_sum
    intro j hj
    have hnot : ¬ j < Nat.find hex := by simpa only [Finset.mem_range] using hj
    simp only [occupationTerm, avoiding_before_first_discrete_hit p ω hex j, hnot, if_false]
  rw [hfinite]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : j < Nat.find hex := Finset.mem_range.mp hj
  simp only [occupationTerm, avoiding_before_first_discrete_hit p ω hex j, hlt, if_true]

private theorem firstHittingTime_occupation_ae (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂sampleLaw p start,
      firstHittingTime p ω = ∑' j : ℕ, occupationTerm p ω.val j := by
  filter_upwards [sample_discrete_hit_ae p start] with ω hex
  exact occupation_at_finite_hit p ω hex

end
end CurieWeiss.Stochastic.CTMC
