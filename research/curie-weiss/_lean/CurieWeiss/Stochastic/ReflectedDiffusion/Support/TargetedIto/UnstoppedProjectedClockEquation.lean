module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericProjectedCoefficients
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockWeightedPrimitive
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                           
                                                                           
                                                                
private def unstoppedSourcePairProjectedDriftProfile (p : Parameters)
    (X Y : ContinuousPath) : ContinuousPath :=
  ⟨fun q => extendedDrift p (X q)-extendedDrift p (Y q),by
    obtain ⟨L,hL⟩ := generic_source_drift_global_lipschitz p
    exact (hL.continuous.comp X.continuous).sub (hL.continuous.comp Y.continuous)⟩

private theorem unstopped_source_pair_clock_difference_equation
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (θ : Ω → ℝ≥0∞) :
    ∀ᵐ ω : Ω ∂μ,∀ T : ℝ≥0,
      let q := boundedClock (θ ω) T;
      X ω q-Y ω q=actualTimePrimitive (unstoppedSourcePairProjectedDriftProfile p (X ω) (Y ω)) q+
        (I ω q-J ω q)+(R ω q-S ω q) := by
  obtain ⟨L,hL⟩ := generic_source_drift_global_lipschitz p
  filter_upwards [hX.equation,hY.equation] with ω hx hy
  intro T
  dsimp only
  let q := boundedClock (θ ω) T
  have hCX : Continuous (fun r : ℝ => extendedDrift p (X ω (Real.toNNReal r))) :=
    hL.continuous.comp ((X ω).continuous.comp continuous_real_toNNReal)
  have hCY : Continuous (fun r : ℝ => extendedDrift p (Y ω (Real.toNNReal r))) :=
    hL.continuous.comp ((Y ω).continuous.comp continuous_real_toNNReal)
  change X ω q-Y ω q=(∫ r in (0:ℝ)..(q:ℝ),
      extendedDrift p (X ω (Real.toNNReal r))-extendedDrift p (Y ω (Real.toNNReal r)))+
    (I ω q-J ω q)+(R ω q-S ω q)
  rw [intervalIntegral.integral_sub (hCX.intervalIntegrable (μ := volume) 0 (q:ℝ))
    (hCY.intervalIntegrable (μ := volume) 0 (q:ℝ))]
  linarith [hx q,hy q]

private theorem bounded_source_clock_idempotent (θ : ℝ≥0∞) (t : ℝ≥0) :
    boundedClock θ (boundedClock θ t)=boundedClock θ t := by
  apply ENNReal.coe_injective
  change (boundedStopClock θ (boundedStopClock θ t):ℝ≥0∞)=(boundedStopClock θ t:ℝ≥0∞)
  rw [boundedStopClock_coe,boundedStopClock_coe]
  simp only [min_assoc,min_self]

private theorem bounded_source_clock_identity_before_horizon
    (θ : ℝ≥0∞) (T : ℝ≥0) (r : ℝ)
    (hr : r∈Icc (0:ℝ) (boundedClock θ T:ℝ)) :
    boundedClock θ (Real.toNNReal r)=Real.toNNReal r := by
  let q := boundedClock θ T
  have hqθ : (q:ℝ≥0∞)≤θ := by
    change (boundedStopClock θ T:ℝ≥0∞)≤θ
    rw [boundedStopClock_coe]
    exact min_le_right _ _
  have hrr : Real.toNNReal r≤q := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
  exact boundedStopClock_before θ (Real.toNNReal r)
    ((show (Real.toNNReal r:ℝ≥0∞)≤(q:ℝ≥0∞) by exact_mod_cast hrr).trans hqθ)

private def unstoppedUpperDriftEnergySum (p : Parameters) (X Y : ContinuousPath)
    (θ : ℝ≥0∞) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n),(X (boundedClock θ (dyadicLeft T n k).val)-Y (boundedClock θ (dyadicLeft T n k).val))*
    (actualTimePrimitive (unstoppedSourcePairProjectedDriftProfile p X Y)
        (boundedClock θ ((dyadicLeft T n k).val+dyadicStepWidth T n))-
      actualTimePrimitive (unstoppedSourcePairProjectedDriftProfile p X Y)
        (boundedClock θ (dyadicLeft T n k).val))

private theorem unstopped_upper_drift_sum_eq_stopped_test
    (p : Parameters) (X Y : ContinuousPath) (θ : ℝ≥0∞) (T : ℝ≥0) (n : ℕ) :
    unstoppedUpperDriftEnergySum p X Y θ T n=
      sourceWeightedClockPrimitiveSum (sourceCommonClockPath X θ-sourceCommonClockPath Y θ)
        (unstoppedSourcePairProjectedDriftProfile p X Y) θ T n := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [sourceCommonClockPath,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    ContinuousMap.sub_apply,bounded_source_clock_idempotent]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
