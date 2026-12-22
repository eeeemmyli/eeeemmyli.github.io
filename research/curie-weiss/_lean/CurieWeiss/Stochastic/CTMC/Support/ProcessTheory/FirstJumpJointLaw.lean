module

import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.FirstJump
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.HoldingTimes

/-! Ordinary private actual first-jump joint-law candidates; no physical Markov claim. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped BigOperators
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem scaled_first_mark_law (p : Parameters) (start : State p) :
    markLaw.map (fun e : ℕ → ℝ => e 0 / exitRate p start) =
      expMeasure (exitRate p start) := by
  calc
    _ = (markLaw.map (fun e : ℕ → ℝ => e 0)).map
        (fun x : ℝ => x / exitRate p start) := by
      symm
      exact Measure.map_map (by fun_prop) (measurable_pi_apply 0)
    _ = unitExponentialLaw.map (fun x : ℝ => x / exitRate p start) := by rw [marks_marginal]
    _ = _ := ProcessTheory.exp1_div_map _ (exitRate_pos_le p start).1

private theorem first_jump_joint_law (p : Parameters) (start : State p) :
    (sampleLaw p start).map (fun ω : Sample p => (ω.val.1 1, clockSum p ω.val 1)) =
      (embeddedKernel p start).prod (expMeasure (exitRate p start)) := by
  have heq : (fun ω : Sample p => (ω.val.1 1, clockSum p ω.val 1)) =ᵐ[sampleLaw p start]
      (fun ω : Sample p => (ω.val.1 1, ω.val.2 0 / exitRate p start)) := by
    filter_upwards [sample_initial_ae p start] with ω hω
    simp [clockSum, hω]
  calc
    _ = (sampleLaw p start).map
        (fun ω : Sample p => (ω.val.1 1, ω.val.2 0 / exitRate p start)) := Measure.map_congr heq
    _ = ((sampleLaw p start).map (Subtype.val : Sample p → RawSample p)).map
        (fun q : RawSample p => (q.1 1, q.2 0 / exitRate p start)) := by
      symm
      exact Measure.map_map (by fun_prop) measurable_subtype_coe
    _ = (drivingLaw p start).map
        (fun q : RawSample p => (q.1 1, q.2 0 / exitRate p start)) := by rw [sampleLaw_map]
    _ = ((skeletonLaw p start).map (fun y => y 1)).prod
        (markLaw.map (fun e : ℕ → ℝ => e 0 / exitRate p start)) := by
      change ((skeletonLaw p start).prod markLaw).map
        (Prod.map (fun y : ℕ → State p => y 1)
          (fun e : ℕ → ℝ => e 0 / exitRate p start)) = _
      exact (Measure.map_prod_map _ _ (measurable_pi_apply 1) (by fun_prop)).symm
    _ = _ := by rw [skeleton_one_marginal, scaled_first_mark_law]

private theorem first_jump_joint_rectangle (p : Parameters) (start : State p)
    (A : Set (State p)) (B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    sampleLaw p start {ω | ω.val.1 1 ∈ A ∧ clockSum p ω.val 1 ∈ B} =
      embeddedKernel p start A * expMeasure (exitRate p start) B := by
  letI : IsProbabilityMeasure (expMeasure (exitRate p start)) :=
    isProbabilityMeasure_expMeasure (exitRate_pos_le p start).1
  have hm : Measurable (fun ω : Sample p => (ω.val.1 1, clockSum p ω.val 1)) :=
    (((measurable_pi_apply 1).comp measurable_fst).comp measurable_subtype_coe).prodMk
      ((renewal_measurable p 1).comp measurable_subtype_coe)
  have he := congrArg (fun μ : Measure (State p × ℝ) => μ (A ×ˢ B))
    (first_jump_joint_law p start)
  rw [Measure.map_apply hm (hA.prod hB), Measure.prod_prod] at he
  simpa only [Set.preimage, Set.mem_prod] using he

end
end CurieWeiss.Stochastic.CTMC
