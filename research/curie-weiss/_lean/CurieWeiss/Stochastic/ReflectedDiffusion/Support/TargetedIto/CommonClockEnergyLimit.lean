module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockFiniteEnergy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceCommonClockIsometry
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                         
                                                                          
                                                                             
private theorem stopped_source_common_clock_energy_inequality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    (∫ ω : Ω,(X ω (boundedClock (theta ω) T)-Y ω (boundedClock (theta ω) T))^2 ∂μ)≤
      2*(∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (theta ω) T:ℝ),
        (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
        (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
         CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))) ∂μ)+
      (∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (theta ω) T:ℝ),
        (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2) ∂μ) := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let Z (ω : Ω) : ContinuousPath := sourceCommonClockPath (X ω) (theta ω)-sourceCommonClockPath (Y ω) (theta ω)
  let M (ω : Ω) : ContinuousPath := sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω)
  let P (ω : Ω) : ContinuousPath := sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω)
  let q (n : ℕ) := ∫ ω : Ω,sourceWeightedClockPrimitiveSum (X ω-Y ω)
    (sourcePairDriftProfile p (X ω) (Y ω)) (theta ω) T n ∂μ
  let c (n : ℕ) := ∫ ω : Ω,actualCommonClockReflectionSum X Y R S T n ω ∂μ
  let cp (n : ℕ) := ∫ ω : Ω,max (actualCommonClockReflectionSum X Y R S T n ω) 0 ∂μ
  let b (n : ℕ) := ∫ ω : Ω,sourceDyadicSquareIncrementSum (P ω) T n ∂μ
  let e (n : ℕ) := ∫ ω : Ω,sourceDyadicMixedIncrementSum (M ω) (P ω) T n ∂μ
  let ep (n : ℕ) := ∫ ω : Ω,|sourceDyadicMixedIncrementSum (M ω) (P ω) T n| ∂μ
  let A := ∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (theta ω) T:ℝ),
    (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
    (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
     CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))) ∂μ
  let K := ∫ ω : Ω,(M ω T)^2 ∂μ
  let L := ∫ ω : Ω,(Z ω T)^2 ∂μ
  have hDrift := stopped_source_common_clock_drift_energy_expectation_limit μ F W hW p v X R I Y S J hX hY T
  have hReflection := actual_common_clock_reflection_positive_part_limit μ F W hW p v X R I Y S J hX hY T
  have hBV := stopped_source_common_clock_BV_square_expectation_zero μ F W hW p v X R I Y S J hX hY T
  have hMixed := stopped_source_common_clock_mixed_energy_zero μ F W hW p v X R I Y S J hX hY T
  have hFinite (n : ℕ) : L=2*q n+2*c n+K+b n+e n :=
    stopped_source_common_clock_finite_energy_identity μ F W hW p v X R I Y S J hX hY T n
  have hc (n : ℕ) : c n≤cp n :=
    integral_mono_ae ((hReflection.1 n).1) ((hReflection.1 n).2)
      (Filter.Eventually.of_forall (fun ω => le_max_left _ _))
  have he (n : ℕ) : e n≤ep n :=
    integral_mono_ae (hMixed.1 n) (hMixed.1 n).abs
      (Filter.Eventually.of_forall (fun ω => le_abs_self _))
  have hBound (n : ℕ) : L≤2*q n+2*cp n+K+b n+ep n := by
    rw [hFinite n]
    linarith [hc n,he n]
  have hq : Tendsto q atTop (𝓝 A) := hDrift.2.2
  have hcp : Tendsto cp atTop (𝓝 (0:ℝ)) := hReflection.2.1
  have hb : Tendsto b atTop (𝓝 (0:ℝ)) := hBV.2
  have hep : Tendsto ep atTop (𝓝 (0:ℝ)) := hMixed.2
  have h2q : Tendsto (fun n : ℕ => 2*q n) atTop (𝓝 (2*A)) := tendsto_const_nhds.mul hq
  have h2cp : Tendsto (fun n : ℕ => 2*cp n) atTop (𝓝 (2*(0:ℝ))) := tendsto_const_nhds.mul hcp
  have hLimit : Tendsto (fun n : ℕ => 2*q n+2*cp n+K+b n+ep n) atTop (𝓝 (2*A+K)) := by
    simpa only [mul_zero,add_zero] using (((h2q.add h2cp).add tendsto_const_nhds).add hb).add hep
  have hEnergy : L≤2*A+K :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hLimit (Filter.Eventually.of_forall hBound)
  have hIsometry : K=(∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (theta ω) T:ℝ),
      (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2) ∂μ) :=
    generic_stopped_source_common_clock_isometry μ F W hW p v X R I Y S J hX hY T
  rw [hIsometry] at hEnergy
  exact hEnergy

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
