module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFirstZeroHit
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

                                                                      
                                                                    
private theorem stopped_source_common_clock_square_fubini
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let Z : ℝ → Ω → ℝ := fun r ω => X ω (boundedClock (θ ω) (Real.toNNReal r))-
      Y ω (boundedClock (θ ω) (Real.toNNReal r));
    Measurable (fun z : ℝ×Ω => (Z z.1 z.2)^2) ∧
    Integrable (fun z : ℝ×Ω => (Z z.1 z.2)^2)
      ((volume.restrict (uIoc (0:ℝ) (T:ℝ))).prod μ) ∧
    Integrable (fun ω : Ω => ∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) μ ∧
    (∫ ω : Ω,(∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) ∂μ)=
      ∫ r in (0:ℝ)..(T:ℝ),(∫ ω : Ω,(Z r ω)^2 ∂μ) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let Z (r : ℝ) (ω : Ω) := X ω (boundedClock (θ ω) (Real.toNNReal r))-
    Y ω (boundedClock (θ ω) (Real.toNNReal r))
  let f (z : ℝ×Ω) : ℝ := (Z z.1 z.2)^2
  let ν : Measure ℝ := volume.restrict (uIoc (0:ℝ) (T:ℝ))
  haveI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hCont (ω : Ω) : Continuous (fun r : ℝ => (Z r ω)^2) := by
    let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
    exact (P.continuous.comp continuous_real_toNNReal).pow 2
  have hPoint (r : ℝ) : Measurable (fun ω : Ω => (Z r ω)^2) := by
    have hx := (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ (Real.toNNReal r)).1
    have hy := (generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ (Real.toNNReal r)).1
    exact ((hx.sub hy).pow_const 2).mono (F.le _) le_rfl
  have hJoint : Measurable f := measurable_uncurry_of_continuous_of_measurable hCont hPoint
  have hBounds : ∀ᵐ ω : Ω ∂μ,∀ r : ℝ,‖f (r,ω)‖≤1 := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    intro r
    let q := boundedClock (θ ω) (Real.toNNReal r)
    have hz : |X ω q-Y ω q|≤1 := by
      apply abs_le.mpr
      constructor <;> linarith [(hx q).1,(hx q).2,(hy q).1,(hy q).2]
    have hs := mul_self_le_mul_self (abs_nonneg (X ω q-Y ω q)) hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (X ω q-Y ω q)]
  have hProdBound : ∀ᵐ z : ℝ×Ω ∂ν.prod μ,‖f z‖≤1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hJoint.norm measurable_const)).2
    exact Filter.Eventually.of_forall (fun r => hBounds.mono (fun ω hω => hω r))
  have hInt : Integrable f (ν.prod μ) :=
    (integrable_const (1:ℝ)).mono' hJoint.aestronglyMeasurable hProdBound
  have hFull : Integrable (fun ω : Ω => ∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) μ := by
    simpa only [ν,f,intervalIntegral.integral_of_le T.coe_nonneg,uIoc_of_le T.coe_nonneg] using hInt.integral_prod_right
  refine ⟨hJoint,hInt,hFull,?_⟩
  exact (intervalIntegral_integral_swap hInt).symm

/-! The random-endpoint integral needs no new indicator theorem: below its
endpoint the clock is exactly the identity; nonnegative interval extension
then supplies the desired comparison. Endpoints (including theta infinity
and T zero) are retained exactly. -/
private theorem stopped_source_common_clock_square_integral_exchange_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    (∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
      (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2) ∂μ)≤
      ∫ r in (0:ℝ)..(T:ℝ),(∫ ω : Ω,
        (X ω (boundedClock (θ ω) (Real.toNNReal r))-
          Y ω (boundedClock (θ ω) (Real.toNNReal r)))^2 ∂μ) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let H (q : ℝ≥0) (ω : Ω) := X ω q-Y ω q
  let Z (r : ℝ) (ω : Ω) := X ω (boundedClock (θ ω) (Real.toNNReal r))-
    Y ω (boundedClock (θ ω) (Real.toNNReal r))
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hHN (q : ℝ≥0) : Measurable[F q] (H q) := (hX.adaptedX q).sub (hY.adaptedX q)
  have hc (ω : Ω) : Continuous (fun q : ℝ≥0 => H q ω) := (X ω).continuous.sub (Y ω).continuous
  have hHB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤1 := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    intro q
    apply abs_le.mpr
    constructor <;> dsimp only [H] <;> linarith [(hx q).1,(hx q).2,(hy q).1,(hy q).2]
  have hOrig := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ H hHN hc
    1 zero_le_one hHB).1
  obtain ⟨hMeas,hProd,hFull,hSwap⟩ := stopped_source_common_clock_square_fubini μ F p v
    W X R I Y S J hX hY T
  have hPath (ω : Ω) : (∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),(H (Real.toNNReal r) ω)^2)≤
      ∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2 := by
    let q := boundedClock (θ ω) T
    have hqθ : (q:ℝ≥0∞)≤θ ω := by
      change (boundedStopClock (θ ω) T:ℝ≥0∞)≤θ ω
      rw [boundedStopClock_coe]
      exact min_le_right _ _
    have hqT : (q:ℝ)≤(T:ℝ) := by exact_mod_cast boundedStopClock_le (θ ω) T
    have hId : (∫ r in (0:ℝ)..(q:ℝ),(H (Real.toNNReal r) ω)^2)=
        ∫ r in (0:ℝ)..(q:ℝ),(Z r ω)^2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le q.coe_nonneg] at hr
      have hrr : Real.toNNReal r≤q := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      have hrθ : (Real.toNNReal r:ℝ≥0∞)≤θ ω :=
        (show (Real.toNNReal r:ℝ≥0∞)≤(q:ℝ≥0∞) by exact_mod_cast hrr).trans hqθ
      have hclock : boundedClock (θ ω) (Real.toNNReal r)=Real.toNNReal r :=
        boundedStopClock_before (θ ω) (Real.toNNReal r) hrθ
      dsimp only [Z,H]
      rw [hclock]
    rw [hId]
    have hContinuous : Continuous (fun r : ℝ => (Z r ω)^2) := by
      let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
      exact (P.continuous.comp continuous_real_toNNReal).pow 2
    exact intervalIntegral.integral_mono_interval le_rfl q.coe_nonneg hqT
      (Filter.Eventually.of_forall (fun r => sq_nonneg _))
      (hContinuous.intervalIntegrable (μ := volume) 0 (T:ℝ))
  calc
    _ ≤ ∫ ω : Ω,(∫ r in (0:ℝ)..(T:ℝ),(Z r ω)^2) ∂μ :=
      integral_mono_ae hOrig hFull (Filter.Eventually.of_forall hPath)
    _ = ∫ r in (0:ℝ)..(T:ℝ),(∫ ω : Ω,(Z r ω)^2 ∂μ) := hSwap

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
