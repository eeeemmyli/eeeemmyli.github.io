module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.ExponentialLaws
import all CurieWeiss.Stochastic.CTMC.Support.NumericWeights
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLawProbability
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeInitialMarginal
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLawMap
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtMeasurable
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtZero
import CurieWeiss.Stochastic.CTMC.Frozen.MarksMarginal

/-! Actual first renewal-interval law. Candidate, not admitted; no claim of first state change yet. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem sample_initial_ae (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂sampleLaw p start, ω.val.1 0 = start := by
  have hm : Measurable (fun ω : Sample p => stateAt p ω 0) := stateAt_measurable p 0
  have he := congrArg (fun μ : Measure (State p) => μ {start}) (initial_marginal p start)
  rw [Measure.map_apply hm (measurableSet_singleton start)] at he
  have hprob : sampleLaw p start {ω | stateAt p ω 0 = start} = 1 := by
    simpa [Set.preimage] using he
  have hae := (mem_ae_iff_prob_eq_one
    (measurableSet_eq_fun hm measurable_const)).mpr hprob
  change ∀ᵐ ω ∂sampleLaw p start, stateAt p ω 0 = start at hae
  simpa only [stateAt_zero] using hae

private theorem sample_first_mark_map (p : Parameters) (start : State p) :
    (sampleLaw p start).map (fun ω : Sample p => ω.val.2 0) = unitExponentialLaw := by
  calc
    _ = ((sampleLaw p start).map (Subtype.val : Sample p → RawSample p)).map
        (fun q : RawSample p => q.2 0) := by
      symm
      exact Measure.map_map ((measurable_pi_apply 0).comp measurable_snd) measurable_subtype_coe
    _ = (drivingLaw p start).map (fun q : RawSample p => q.2 0) := by rw [sampleLaw_map]
    _ = ((drivingLaw p start).map Prod.snd).map (fun e : ℕ → ℝ => e 0) := by
      symm
      exact Measure.map_map (measurable_pi_apply 0) measurable_snd
    _ = unitExponentialLaw := by simp [drivingLaw, marks_marginal]

private theorem first_clock_interval_map (p : Parameters) (start : State p) :
    (sampleLaw p start).map (fun ω : Sample p => clockSum p ω.val 1) =
      expMeasure (exitRate p start) := by
  have hme : Measurable (fun ω : Sample p => ω.val.2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe)
  have heq : (fun ω : Sample p => clockSum p ω.val 1) =ᵐ[sampleLaw p start]
      (fun ω : Sample p => ω.val.2 0 / exitRate p start) := by
    filter_upwards [sample_initial_ae p start] with ω hω
    simp [clockSum, hω]
  calc
    _ = (sampleLaw p start).map (fun ω : Sample p => ω.val.2 0 / exitRate p start) :=
      Measure.map_congr heq
    _ = ((sampleLaw p start).map (fun ω : Sample p => ω.val.2 0)).map
        (fun e : ℝ => e / exitRate p start) := by
      symm
      exact Measure.map_map (by fun_prop) hme
    _ = unitExponentialLaw.map (fun e : ℝ => e / exitRate p start) := by
      rw [sample_first_mark_map]
    _ = expMeasure (exitRate p start) :=
      ProcessTheory.exp1_div_map (exitRate p start) (exitRate_pos_le p start).1

end
end CurieWeiss.Stochastic.CTMC
