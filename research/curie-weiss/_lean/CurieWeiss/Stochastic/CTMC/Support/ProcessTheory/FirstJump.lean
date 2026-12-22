module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.HoldingTimes
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernelSingleton
import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonNextHistory
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtClock

/-! Ordinary private first-jump candidates. No physical Markov or MFPT claim. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem skeleton_one_marginal (p : Parameters) (start : State p) :
    (skeletonLaw p start).map (fun y => y 1) = embeddedKernel p start := by
  unfold skeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_pi_apply 1), Kernel.map_traj_succ_self]
  rw [Measure.map_dirac' (MeasurableEquiv.piUnique
    (fun _ : Finset.Iic 0 => State p)).symm.measurable start]
  change (Measure.dirac ((MeasurableEquiv.piUnique _).symm start)).bind
    (historyKernel p 0) = embeddedKernel p start
  rw [Measure.dirac_bind (historyKernel p 0).measurable]
  simp [historyKernel, Kernel.comap_apply]

private theorem embeddedWeight_self_zero (p : Parameters) (i : State p) :
    embeddedWeight p i i = 0 := by
  have hn : i.val ≠ i.val + 1 := by omega
  simp [embeddedWeight, hn]

private theorem skeleton_first_change_ae (p : Parameters) (start : State p) :
    ∀ᵐ y ∂skeletonLaw p start, y 1 ≠ start := by
  rw [ae_iff]
  have he := congrArg (fun μ : Measure (State p) => μ {start})
    (skeleton_one_marginal p start)
  rw [Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton start),
    embeddedKernel_singleton, embeddedWeight_self_zero, ENNReal.ofReal_zero] at he
  simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using he

private theorem sample_first_change_ae (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂sampleLaw p start, ω.val.1 1 ≠ ω.val.1 0 := by
  have hm : Measurable (fun ω : Sample p => ω.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hmap : (sampleLaw p start).map (fun ω : Sample p => ω.val.1) = skeletonLaw p start := by
    calc
      _ = ((sampleLaw p start).map (Subtype.val : Sample p → RawSample p)).map Prod.fst := by
        symm
        exact Measure.map_map (μ := sampleLaw p start) measurable_fst measurable_subtype_coe
      _ = (drivingLaw p start).map Prod.fst := by rw [sampleLaw_map]
      _ = skeletonLaw p start := by simp [drivingLaw]
  have hae : ∀ᵐ ω ∂sampleLaw p start, ω.val.1 1 ≠ start := by
    have h := skeleton_first_change_ae p start
    rw [← hmap] at h
    exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).compl).mp h
  filter_upwards [hae, sample_initial_ae p start] with ω hn hzero
  simpa only [hzero] using hn

private theorem first_interval_is_first_state_change (p : Parameters) (start : State p) :
    ∀ᵐ ω ∂sampleLaw p start,
      (∀ t : ℝ≥0, (t:ℝ) < clockSum p ω.val 1 → stateAt p ω t = start) ∧
      stateAt p ω ⟨clockSum p ω.val 1, sampleClock_nonneg p ω 1⟩ ≠ start := by
  filter_upwards [sample_initial_ae p start, sample_first_change_ae p start] with ω hzero hone
  constructor
  · intro t ht
    have hindex : clockIndex p ω t = 0 := by
      apply (clockIndex_characterization p ω t 0).mpr
      exact ⟨by simpa [clockSum] using t.property, ht⟩
    simpa only [stateAt, hindex] using hzero
  · rw [stateAt_clock]
    simpa only [hzero] using hone

end
end CurieWeiss.Stochastic.CTMC
