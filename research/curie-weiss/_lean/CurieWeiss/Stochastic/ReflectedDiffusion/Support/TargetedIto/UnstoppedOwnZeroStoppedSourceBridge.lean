module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedRandomClockL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedClockAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFirstZeroHit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedSourceMFPT
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GenericCells StochasticIntegration
noncomputable section

                                                                        
                                                                    
                                                                            
                                                                                   
private theorem source_stopped_at_own_zero_first_hit (X : ContinuousPath) :
    firstZeroHit (sourceCommonClockPath X (firstZeroHit X))=firstZeroHit X := by
  apply le_antisymm
  · by_cases hTop : firstZeroHit X=∞
    · rw [hTop]
      exact le_top
    · obtain ⟨r,hr,hXr,hFirst⟩ := generic_firstZeroHit_attained X hTop
      have hZero : sourceCommonClockPath X (firstZeroHit X) r=0 := by
        change X (boundedClock (firstZeroHit X) r)=0
        rw [hr]
        simpa [boundedClock] using hXr
      have h := (generic_firstZeroHit_le_iff (sourceCommonClockPath X (firstZeroHit X)) r).2
        ⟨r,le_rfl,hZero⟩
      exact h.trans_eq hr.symm
  · change firstZeroHit X≤sInf ((fun t : ℝ≥0 => (t:ℝ≥0∞)) ''
      {t : ℝ≥0 | sourceCommonClockPath X (firstZeroHit X) t=0})
    apply le_sInf
    rintro z ⟨t,hZero,rfl⟩
    have h := (generic_firstZeroHit_le_iff X (boundedClock (firstZeroHit X) t)).2
      ⟨boundedClock (firstZeroHit X) t,le_rfl,hZero⟩
    have hclock : (boundedClock (firstZeroHit X) t : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
      change (boundedStopClock (firstZeroHit X) t : ℝ≥0∞) ≤ (t : ℝ≥0∞)
      rw [boundedStopClock_coe]
      exact min_le_left _ _
    exact h.trans hclock

private theorem source_stopped_at_own_zero_absorbed (X : ContinuousPath) :
    ∀ t : ℝ≥0,firstZeroHit (sourceCommonClockPath X (firstZeroHit X))≤(t:ℝ≥0∞) →
      sourceCommonClockPath X (firstZeroHit X) t=0 := by
  intro t ht
  rw [source_stopped_at_own_zero_first_hit] at ht
  have hFin : firstZeroHit X≠∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  obtain ⟨r,hr,hXr,hFirst⟩ := generic_firstZeroHit_attained X hFin
  have hrt : (r:ℝ≥0∞)≤(t:ℝ≥0∞) := hr ▸ ht
  change X (boundedClock (firstZeroHit X) t)=0
  rw [hr]
  simpa only [boundedClock,min_eq_right hrt,ENNReal.toNNReal_coe] using hXr

private theorem source_le_zero_before_first_zero (X : ContinuousPath)
    (hX0 : X 0≤0) (t : ℝ≥0) (ht : (t:ℝ≥0∞)≤firstZeroHit X) : X t≤0 := by
  by_contra hn
  have hXt : 0<X t := lt_of_not_ge hn
  obtain ⟨r,hr,hXr⟩ := (intermediate_value_Icc (show (0:ℝ≥0)≤t from zero_le)
    X.continuous.continuousOn) ⟨hX0,hXt.le⟩
  have hrt : r<t := lt_of_le_of_ne hr.2 (by intro he;subst r;linarith [hXr])
  have hHit := (generic_firstZeroHit_le_iff X r).2 ⟨r,le_rfl,hXr⟩
  have htr : t≤r := by exact_mod_cast ht.trans hHit
  exact (not_lt_of_ge htr) hrt

private theorem source_own_zero_clock_identity_before_horizon
    (X : ContinuousPath) (T : ℝ≥0) (r : ℝ)
    (hr : r∈Icc (0:ℝ) (boundedClock (firstZeroHit X) T:ℝ)) :
    boundedClock (firstZeroHit X) (Real.toNNReal r)=Real.toNNReal r := by
  let q := boundedClock (firstZeroHit X) T
  have hqHit : (q:ℝ≥0∞)≤firstZeroHit X := by
    change (boundedStopClock (firstZeroHit X) T:ℝ≥0∞)≤_
    rw [boundedStopClock_coe]
    exact min_le_right _ _
  have hrq : Real.toNNReal r≤q := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
  exact boundedStopClock_before (firstZeroHit X) (Real.toNNReal r)
    ((show (Real.toNNReal r:ℝ≥0∞)≤(q:ℝ≥0∞) by exact_mod_cast hrq).trans hqHit)

private theorem unstopped_own_zero_public_sum_eq_raw
    {Ω : Type*} (p : Parameters) (X W : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    stoppedNoiseSum p (fun η => sourceCommonClockPath (X η) (firstZeroHit (X η))) W T n ω=
      genericRawStoppedDyadicSum T n (fun η => firstZeroHit (X η))
        (fun q η => extendedSigma p (X η q.val)) W ω := by
  unfold stoppedNoiseSum genericRawStoppedDyadicSum
  apply Finset.sum_congr rfl
  intro k _
  rw [source_stopped_at_own_zero_first_hit]
  by_cases hs : ((dyadicLeft T n k).val:ℝ≥0∞)<firstZeroHit (X ω)
  · have hClock : boundedClock (firstZeroHit (X ω)) (dyadicLeft T n k).val = (dyadicLeft T n k).val :=
      boundedStopClock_before (firstZeroHit (X ω)) (dyadicLeft T n k).val hs.le
    simp only [dyadicLeft,dyadicStepWidth] at hs ⊢
    simp only [hs,ite_true]
    change extendedSigma p (X ω (boundedClock (firstZeroHit (X ω)) (dyadicLeft T n k).val))*_=extendedSigma p (X ω (dyadicLeft T n k).val)*_
    rw [hClock]
  · simp only [dyadicLeft,dyadicStepWidth] at hs ⊢
    simp only [hs,ite_false,zero_mul]

private theorem unstopped_source_stopped_at_own_zero_is_source
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) :
    IsStoppedSourceSolution p v μ F W
      (fun ω => sourceCommonClockPath (X ω) (firstZeroHit (X ω)))
      (fun ω => sourceCommonClockPath (R ω) (firstZeroHit (X ω)))
      (fun ω => sourceCommonClockPath (I ω) (firstZeroHit (X ω))) := by
  let τ (ω : Ω) := firstZeroHit (X ω)
  let X0 (ω : Ω) := sourceCommonClockPath (X ω) (τ ω)
  let R0 (ω : Ω) := sourceCommonClockPath (R ω) (τ ω)
  let I0 (ω : Ω) := sourceCommonClockPath (I ω) (τ ω)
  have hτ : IsStoppingTime F τ := generic_firstZeroHit_isStoppingTime F X hSol.adaptedX
  have hEval (Y : Ω → ContinuousPath) (hY : ∀ t : ℝ≥0,Measurable[F t] (fun ω => Y ω t))
      (t : ℝ≥0) : Measurable[F t] (fun ω => sourceCommonClockPath (Y ω) (τ ω) t) :=
    generic_continuous_stopped_evaluation_measurable F Y hY τ hτ t
  have hPathMeas (Y : Ω → ContinuousPath)
      (hY : ∀ t : ℝ≥0,Measurable[F t] (fun ω => Y ω t)) :
      Measurable (fun ω => sourceCommonClockPath (Y ω) (τ ω)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (hEval Y hY t).mono (F.le t) le_rfl
  refine {
    measurableX := hPathMeas X hSol.adaptedX
    measurableR := hPathMeas R hSol.adaptedR
    measurableI := hPathMeas I hSol.adaptedI
    adaptedX := hEval X hSol.adaptedX
    adaptedR := hEval R hSol.adaptedR
    adaptedI := hEval I hSol.adaptedI
    initial := ?_
    regulatorInitial := ?_
    regulatorMonotone := ?_
    regulatorContact := ?_
    physical := ?_
    absorbed := Filter.Eventually.of_forall (fun ω => source_stopped_at_own_zero_absorbed (X ω))
    integralLimit := ?_
    equation := ?_ }
  · filter_upwards [hSol.initial] with ω hω
    change X ω (boundedClock (τ ω) 0)=v.val
    rw [show boundedClock (τ ω) 0=0 from boundedStopClock_zero (τ ω)]
    exact hω
  · filter_upwards [hSol.regulatorInitial] with ω hω
    change R ω (boundedClock (τ ω) 0)=0
    rw [show boundedClock (τ ω) 0=0 from boundedStopClock_zero (τ ω)]
    exact hω
  · filter_upwards [hSol.regulatorMonotone] with ω hω
    exact source_common_clock_monotone (R ω) (τ ω) hω
  · filter_upwards [hSol.regulatorContact] with ω hω
    exact source_common_clock_contact (X ω) (R ω) (τ ω) hω
  · filter_upwards [hSol.initial,hSol.lowerBarrier] with ω hInit hLower
    intro t
    let q := boundedClock (τ ω) t
    have hq : (q:ℝ≥0∞)≤firstZeroHit (X ω) := by
      change (boundedStopClock (τ ω) t:ℝ≥0∞)≤τ ω
      rw [boundedStopClock_coe]
      exact min_le_right _ _
    have hInitial : X ω 0≤0 := by rw [hInit];exact v.property.2
    exact ⟨hLower q,source_le_zero_before_first_zero (X ω) hInitial q hq⟩
  · intro T
    have he (n : ℕ) : stoppedNoiseSum p X0 W T n=
        genericRawStoppedDyadicSum T n τ (fun q η => extendedSigma p (X η q.val)) W :=
      funext (unstopped_own_zero_public_sum_eq_raw p X W T n)
    have hMask : (fun η : Ω => min (∞ : ℝ≥0∞) (τ η)) = τ :=
      funext (fun _ => min_eq_right le_top)
    have h := (generic_unstopped_source_random_clock_L2_mean μ F W hW p v X R I hSol τ hτ T).2.2.2
    change Tendsto (fun n => eLpNorm (fun ω : Ω => stoppedNoiseSum p X0 W T n ω-
      I ω (boundedClock (τ ω) T)) 2 μ) atTop (𝓝 (0:ℝ≥0∞))
    simpa only [he,hMask] using h
  · filter_upwards [hSol.equation] with ω hEq
    intro t
    let q := boundedClock (τ ω) t
    have hHit : firstZeroHit (X0 ω)=τ ω := source_stopped_at_own_zero_first_hit (X ω)
    have hIntegral : (∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (X0 ω (Real.toNNReal r)))=
        ∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (X ω (Real.toNNReal r)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le q.coe_nonneg] at hr
      change extendedDrift p (X ω (boundedClock (τ ω) (Real.toNNReal r)))=extendedDrift p (X ω (Real.toNNReal r))
      rw [source_own_zero_clock_identity_before_horizon (X ω) t r hr]
    change X ω q=v.val+(∫ r in (0:ℝ)..(boundedClock (firstZeroHit (X0 ω)) t:ℝ),
      extendedDrift p (X0 ω (Real.toNNReal r)))+I ω q+R ω q
    rw [hHit]
    change X ω q=v.val+(∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (X0 ω (Real.toNNReal r)))+I ω q+R ω q
    rw [hIntegral]
    exact hEq q

private theorem unstopped_source_original_first_hit_MFPT_without_unstopped_uniqueness
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)
      μ F W X R I) :
    Measurable (fun ω : Ω => firstZeroHit (X ω)) ∧
    (∀ᵐ ω : Ω ∂μ,firstZeroHit (X ω)≠∞) ∧
    Integrable (fun ω : Ω => (firstZeroHit (X ω)).toReal) μ ∧
    (∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ)=GD p i := by
  let X0 (ω : Ω) := sourceCommonClockPath (X ω) (firstZeroHit (X ω))
  let R0 (ω : Ω) := sourceCommonClockPath (R ω) (firstZeroHit (X ω))
  let I0 (ω : Ω) := sourceCommonClockPath (I ω) (firstZeroHit (X ω))
  have hStop := unstopped_source_stopped_at_own_zero_is_source μ F W hW p
    (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) X R I hSol
  have h := generic_stopped_source_actual_first_hit_MFPT μ F W hW p i X0 R0 I0 hStop
  have he (ω : Ω) : firstZeroHit (X0 ω)=firstZeroHit (X ω) :=
    source_stopped_at_own_zero_first_hit (X ω)
  simpa only [he] using h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
