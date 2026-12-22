module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperClockRegulatorL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedProjectedClockEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedContinuousAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedSquareTimeRiemann
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                                                   
                                                                                   
private theorem unstopped_upper_clock_square_fubini
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    let Z : ℝ → Ω → ℝ := fun r ω => X ω (boundedClock (θ ω) (Real.toNNReal r))-
      Y ω (boundedClock (θ ω) (Real.toNNReal r));
    Measurable (fun z : ℝ×Ω => (Z z.1 z.2)^2) ∧
    Integrable (fun z : ℝ×Ω => (Z z.1 z.2)^2)
      ((volume.restrict (uIoc (0:ℝ) (T:ℝ))).prod μ) ∧
    Integrable (fun ω : Ω => ∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) μ ∧
    (∫ ω : Ω,(∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) ∂μ)=
      ∫ r in (0:ℝ)..(T:ℝ),(∫ ω : Ω,(Z r ω)^2 ∂μ) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  let Z (r : ℝ) (ω : Ω) := X ω (boundedClock (θ ω) (Real.toNNReal r))-
    Y ω (boundedClock (θ ω) (Real.toNNReal r))
  let f (z : ℝ×Ω) : ℝ := (Z z.1 z.2)^2
  let ν : Measure ℝ := volume.restrict (uIoc (0:ℝ) (T:ℝ))
  haveI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  have hCont (ω : Ω) : Continuous (fun r : ℝ => (Z r ω)^2) := by
    let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
    exact (P.continuous.comp continuous_real_toNNReal).pow 2
  have hPoint (r : ℝ) : Measurable (fun ω : Ω => (Z r ω)^2) := by
    have hx := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ (Real.toNNReal r)).1
    have hy := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ (Real.toNNReal r)).1
    exact ((hx.sub hy).pow_const 2).mono (F.le _) le_rfl
  have hJoint : Measurable f := measurable_uncurry_of_continuous_of_measurable hCont hPoint
  have hBounds : ∀ᵐ ω : Ω ∂μ,∀ r : ℝ,‖f (r,ω)‖≤((m:ℝ)+2)^2 := by
    filter_upwards [unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m]
      with ω hω
    intro r
    have hz := hω (Real.toNNReal r)
    have hs := mul_self_le_mul_self (abs_nonneg _) hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (X ω (boundedClock (θ ω) (Real.toNNReal r))-
      Y ω (boundedClock (θ ω) (Real.toNNReal r)))^2≤((m:ℝ)+2)^2
    nlinarith [sq_abs (X ω (boundedClock (θ ω) (Real.toNNReal r))-
      Y ω (boundedClock (θ ω) (Real.toNNReal r)))]
  have hProdBound : ∀ᵐ z : ℝ×Ω ∂ν.prod μ,‖f z‖≤((m:ℝ)+2)^2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hJoint.norm measurable_const)).2
    exact Filter.Eventually.of_forall (fun r => hBounds.mono (fun ω hω => hω r))
  have hInt : Integrable f (ν.prod μ) :=
    (integrable_const (((m:ℝ)+2)^2)).mono' hJoint.aestronglyMeasurable hProdBound
  have hFull : Integrable (fun ω : Ω => ∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) μ := by
    simpa only [ν,f,intervalIntegral.integral_of_le T.coe_nonneg,uIoc_of_le T.coe_nonneg] using hInt.integral_prod_right
  refine ⟨hJoint,hInt,hFull,?_⟩
  exact (intervalIntegral_integral_swap hInt).symm

/-! The random-endpoint integral needs no new indicator theorem: below its
endpoint the clock is exactly the identity; nonnegative interval extension
then supplies the desired comparison. Endpoints (including theta infinity
and T zero) are retained exactly. -/
private theorem unstopped_upper_clock_square_integral_exchange_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    (∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
      (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2) ∂μ)≤
      ∫ r in (0:ℝ)..(T:ℝ),(∫ ω : Ω,
        (X ω (boundedClock (θ ω) (Real.toNNReal r))-
          Y ω (boundedClock (θ ω) (Real.toNNReal r)))^2 ∂μ) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  let H (q : ℝ≥0) (ω : Ω) := X ω (boundedClock (θ ω) q)-Y ω (boundedClock (θ ω) q)
  let Z (r : ℝ) (ω : Ω) := H (Real.toNNReal r) ω
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  have hHN (q : ℝ≥0) : Measurable[F q] (H q) :=
    ((generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ q).1).sub
      ((generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ q).1)
  have hc (ω : Ω) : Continuous (fun q : ℝ≥0 => H q ω) := by
    let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
    exact P.continuous
  have hHB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤(m:ℝ)+2 :=
    unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m
  have hStoppedOrig := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ H hHN hc
    ((m:ℝ)+2) (by positivity) hHB).1
  have hIdent (ω : Ω) :
      (∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),(H (Real.toNNReal r) ω)^2)=
      ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
        (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2 := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (boundedClock (θ ω) T).coe_nonneg] at hr
    dsimp only [H]
    rw [bounded_source_clock_identity_before_horizon (θ ω) T r hr]
  have hOrig : Integrable (fun ω => ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
      (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2) μ := by
    simpa only [hIdent] using hStoppedOrig
  obtain ⟨hMeas,hProd,hFull,hSwap⟩ := unstopped_upper_clock_square_fubini μ F p v
    W X R I Y S J hX hY m T
  have hPath (ω : Ω) : (∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),(H (Real.toNNReal r) ω)^2)≤
      ∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2 := by
    let q := boundedClock (θ ω) T
    have hqθ : (q:ℝ≥0∞)≤θ ω := by
      change (boundedStopClock (θ ω) T:ℝ≥0∞)≤θ ω
      rw [boundedStopClock_coe]
      exact min_le_right _ _
    have hqT : (q:ℝ)≤(T:ℝ) := by exact_mod_cast boundedStopClock_le (θ ω) T
    have hId : (∫ r in (0:ℝ)..(q:ℝ),(H (Real.toNNReal r) ω)^2)=
        ∫ r in (0:ℝ)..(q:ℝ),(Z r ω)^2 := rfl
    rw [hId]
    have hContinuous : Continuous (fun r : ℝ => (Z r ω)^2) := by
      let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
      exact (P.continuous.comp continuous_real_toNNReal).pow 2
    exact intervalIntegral.integral_mono_interval le_rfl q.coe_nonneg hqT
      (Filter.Eventually.of_forall (fun r => sq_nonneg _))
      (hContinuous.intervalIntegrable (μ := volume) 0 (T:ℝ))
  calc
    _ = ∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),(H (Real.toNNReal r) ω)^2) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => (hIdent ω).symm)
    _ ≤ ∫ ω : Ω,(∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) ∂μ :=
      integral_mono_ae hStoppedOrig hFull (Filter.Eventually.of_forall hPath)
    _ = ∫ r in (0:ℝ)..(T:ℝ),(∫ ω : Ω,(Z r ω)^2 ∂μ) := hSwap
private theorem unstopped_upper_clock_square_expectation_regularity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    let e : ℝ≥0 → ℝ := fun t => ∫ ω : Ω,
      (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2 ∂μ;
    Continuous e ∧ e 0=0 ∧ ∀ t : ℝ≥0,0≤e t ∧ e t≤((m:ℝ)+2)^2 := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  let Z (t : ℝ≥0) (ω : Ω) := X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)
  let e (t : ℝ≥0) := ∫ ω : Ω,(Z t ω)^2 ∂μ
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  have hMeas (t : ℝ≥0) : AEStronglyMeasurable (fun ω : Ω => (Z t ω)^2) μ := by
    have hx := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t).1
    have hy := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t).1
    exact (((hx.sub hy).pow_const 2).mono (F.le t) le_rfl).aestronglyMeasurable
  have hBound (t : ℝ≥0) : ∀ᵐ ω : Ω ∂μ,‖(Z t ω)^2‖≤((m:ℝ)+2)^2 := by
    filter_upwards [unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m]
      with ω hω
    have hz := hω t
    have hs := mul_self_le_mul_self (abs_nonneg _) hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2≤((m:ℝ)+2)^2
    nlinarith [sq_abs (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))]
  have hPath (ω : Ω) : Continuous (fun t : ℝ≥0 => (Z t ω)^2) := by
    let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
    exact P.continuous.pow 2
  have hCont : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto (fun q : ℝ≥0 => ∫ ω : Ω,(Z q ω)^2 ∂μ) (𝓝 t)
      (𝓝 (∫ ω : Ω,(Z t ω)^2 ∂μ))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => ((m:ℝ)+2)^2)
    · exact Filter.Eventually.of_forall hMeas
    · exact Filter.Eventually.of_forall hBound
    · exact integrable_const (((m:ℝ)+2)^2)
    · exact Filter.Eventually.of_forall (fun ω => (hPath ω).continuousAt.tendsto)
  have hZero : e 0=0 := by
    have he : (fun ω : Ω => (Z 0 ω)^2)=ᵐ[μ](fun _ : Ω => (0:ℝ)) := by
      filter_upwards [hX.initial,hY.initial] with ω hx hy
      simp [Z,boundedClock,hx,hy]
    exact (integral_congr_ae he).trans (by simp)
  refine ⟨hCont,hZero,fun t => ⟨integral_nonneg (fun ω => sq_nonneg _),?_⟩⟩
  have hInt : Integrable (fun ω : Ω => (Z t ω)^2) μ :=
    (integrable_const (((m:ℝ)+2)^2)).mono' (hMeas t) (hBound t)
  have hLe : (∫ ω : Ω,(Z t ω)^2 ∂μ)≤∫ _ω : Ω,((m:ℝ)+2)^2 ∂μ := by
    apply integral_mono_ae hInt (integrable_const (((m:ℝ)+2)^2))
    filter_upwards [hBound t] with ω hω
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hω)
  simpa using hLe

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
