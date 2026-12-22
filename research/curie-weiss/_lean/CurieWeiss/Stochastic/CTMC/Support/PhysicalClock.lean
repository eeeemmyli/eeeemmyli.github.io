module

import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.ExponentialMarks
import all CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability

/-! Private actual physical-clock lemmas. No real-time process is defined here. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem driving_clock_good (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂drivingLaw p start,
      (∀ j : ℕ, 0 < ω.2 j) ∧
      StrictMono (fun n : ℕ => ∑ j ∈ Finset.range n, ω.2 j / exitRate p (ω.1 j)) ∧
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ω.2 j / exitRate p (ω.1 j))
        atTop atTop := by
  have hm : (drivingLaw p start).map Prod.snd = markLaw := by
    simp [drivingLaw]
  have he : ∀ᵐ e ∂((drivingLaw p start).map Prod.snd),
      (∀ j : ℕ, 0 < e j) ∧
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, e j) atTop atTop := by
    rw [hm]
    filter_upwards [marks_positive, marks_partial_sums_diverge] with e hp hd
    exact ⟨hp, hd⟩
  have hg := ae_of_ae_map measurable_snd.aemeasurable he
  filter_upwards [hg] with ω hω
  exact ⟨hω.1, renewal_sum_strictMono p ω.1 ω.2 hω.1,
    renewal_sum_tendsto_atTop p ω.1 ω.2 (fun j => (hω.1 j).le) hω.2⟩

private theorem renewal_measurable (p : Parameters) (n : ℕ) :
    Measurable (fun ω : (ℕ → State p) × (ℕ → ℝ) =>
      ∑ j ∈ Finset.range n, ω.2 j / exitRate p (ω.1 j)) := by
  have ha : Measurable (exitRate p) := measurable_of_countable _
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_pi_apply j).comp measurable_snd).div
    (ha.comp ((measurable_pi_apply j).comp measurable_fst))

end
end CurieWeiss.Stochastic.CTMC
