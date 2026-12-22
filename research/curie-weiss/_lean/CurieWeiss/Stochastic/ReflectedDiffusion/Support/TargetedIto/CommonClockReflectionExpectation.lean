module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContactDomination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                         
                                                                        
                                                                          
                                                                               
private def actualCommonClockReflectionSum {Ω : Type*}
    (X Y R S : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let theta := min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
  sourceReflectionDifferenceSum
    (sourceCommonClockPath (X ω) theta) (sourceCommonClockPath (Y ω) theta)
    (sourceCommonClockPath (R ω) theta) (sourceCommonClockPath (S ω) theta) T n

private theorem actual_common_clock_reflection_sum_measurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) (n : ℕ) :
    Measurable (actualCommonClockReflectionSum X Y R S T n) := by
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have htheta : IsStoppingTime F theta :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hAX (t : ℝ≥0) :=
    generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX theta htheta t
  have hAY (t : ℝ≥0) :=
    generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY theta htheta t
  change Measurable (fun ω => ∑ i : Fin (2^n),
    (X ω (boundedClock (theta ω) (dyadicLeft T n i).val)-
      Y ω (boundedClock (theta ω) (dyadicLeft T n i).val))*
    ((R ω (boundedClock (theta ω) ((dyadicLeft T n i).val+dyadicStepWidth T n))-
      R ω (boundedClock (theta ω) (dyadicLeft T n i).val))-
     (S ω (boundedClock (theta ω) ((dyadicLeft T n i).val+dyadicStepWidth T n))-
      S ω (boundedClock (theta ω) (dyadicLeft T n i).val))))
  apply Finset.measurable_sum
  intro i _
  let s := (dyadicLeft T n i).val
  let t := s+dyadicStepWidth T n
  have hx := ((hAX s).1).mono (F.le s) le_rfl
  have hy := ((hAY s).1).mono (F.le s) le_rfl
  have hrs := ((hAX s).2.1).mono (F.le s) le_rfl
  have hrt := ((hAX t).2.1).mono (F.le t) le_rfl
  have hss := ((hAY s).2.1).mono (F.le s) le_rfl
  have hst := ((hAY t).2.1).mono (F.le t) le_rfl
  exact (hx.sub hy).mul ((hrt.sub hrs).sub (hst.sub hss))

private theorem actual_common_clock_reflection_positive_part_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    (∀ n : ℕ,Integrable (actualCommonClockReflectionSum X Y R S T n) μ ∧
      Integrable (fun ω => max (actualCommonClockReflectionSum X Y R S T n ω) 0) μ) ∧
    Tendsto (fun n : ℕ => ∫ ω : Ω,max (actualCommonClockReflectionSum X Y R S T n ω) 0 ∂μ)
      atTop (𝓝 (0:ℝ)) ∧
    (∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      (∫ ω : Ω,actualCommonClockReflectionSum X Y R S T n ω ∂μ)<ε) := by
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let f := actualCommonClockReflectionSum X Y R S T
  let G (ω : Ω) := R ω (boundedClock (theta ω) T)+S ω (boundedClock (theta ω) T)
  have hdom := stopped_source_common_clock_contact_integrable_domination μ F W hW p v
    X R I Y S J hX hY T
  have hG : Integrable G μ := hdom.1
  have hbound : ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,|f n ω|≤G ω := by
    simpa only [f,G,theta,actualCommonClockReflectionSum] using hdom.2
  have hFm (n : ℕ) : Measurable (f n) :=
    actual_common_clock_reflection_sum_measurable μ F p v W X R I Y S J hX hY T n
  have hPm (n : ℕ) : AEStronglyMeasurable (fun ω => max (f n ω) 0) μ :=
    ((hFm n).max measurable_const).aestronglyMeasurable
  have hPbound (n : ℕ) : ∀ᵐ ω : Ω ∂μ,‖max (f n ω) 0‖≤G ω := by
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hω n)) ((abs_nonneg _).trans (hω n))
  have hInts (n : ℕ) : Integrable (f n) μ ∧ Integrable (fun ω => max (f n ω) 0) μ := by
    constructor
    · apply hG.mono' (hFm n).aestronglyMeasurable
      filter_upwards [hbound] with ω hω
      simpa only [Real.norm_eq_abs] using hω n
    · exact hG.mono' (hPm n) (hPbound n)
  have hsign : ∀ᵐ ω : Ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,f n ω<ε := by
    simpa only [f,theta,actualCommonClockReflectionSum] using
      stopped_source_common_clock_reflection_difference_sign p v μ F W X R I Y S J hX hY theta T
  have hAE : ∀ᵐ ω : Ω ∂μ,Tendsto (fun n : ℕ => max (f n ω) 0) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hsign] with ω hω
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hω ε hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _)]
    exact max_lt_iff.mpr ⟨hn,hε⟩
  have hLim : Tendsto (fun n : ℕ => ∫ ω : Ω,max (f n ω) 0 ∂μ) atTop (𝓝 (0:ℝ)) := by
    have h := tendsto_integral_of_dominated_convergence G hPm hG hPbound hAE
    simpa only [integral_zero] using h
  refine ⟨hInts,hLim,?_⟩
  intro ε hε
  filter_upwards [hLim.eventually (gt_mem_nhds hε)] with n hn
  have hLe : (∫ ω : Ω,f n ω ∂μ)≤∫ ω : Ω,max (f n ω) 0 ∂μ :=
    integral_mono_ae (hInts n).1 (hInts n).2
      (Filter.Eventually.of_forall (fun ω => le_max_left _ _))
  exact hLe.trans_lt hn

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
