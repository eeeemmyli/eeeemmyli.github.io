module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperMixedEnergy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockFiniteEnergy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperDriftEnergy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperReflectionExpectation
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                                                
                                                                            
                                                                     
private theorem unstopped_upper_clock_finite_energy_identity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) (n : ℕ) :
    let theta : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    let Z : Ω → ContinuousPath := fun ω => sourceCommonClockPath (X ω) (theta ω)-sourceCommonClockPath (Y ω) (theta ω);
    let M : Ω → ContinuousPath := fun ω => sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω);
    let P : Ω → ContinuousPath := fun ω => sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω);
    (∫ ω : Ω,(Z ω T)^2 ∂μ)=
      2*(∫ ω : Ω,unstoppedUpperDriftEnergySum p (X ω) (Y ω) (theta ω) T n ∂μ)+
      2*(∫ ω : Ω,unstoppedUpperReflectionSum X Y R S m T n ω ∂μ)+
      (∫ ω : Ω,(M ω T)^2 ∂μ)+
      (∫ ω : Ω,sourceDyadicSquareIncrementSum (P ω) T n ∂μ)+
      (∫ ω : Ω,sourceDyadicMixedIncrementSum (M ω) (P ω) T n ∂μ) := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  let Z (ω : Ω) : ContinuousPath := sourceCommonClockPath (X ω) (theta ω)-sourceCommonClockPath (Y ω) (theta ω)
  let M (ω : Ω) : ContinuousPath := sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω)
  let P (ω : Ω) : ContinuousPath := sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω)
  let Q (ω : Ω) := unstoppedUpperDriftEnergySum p (X ω) (Y ω) (theta ω) T n
  let C := unstoppedUpperReflectionSum X Y R S m T n
  let N (ω : Ω) := sourceDyadicSquareIncrementSum (M ω) T n
  let B (ω : Ω) := sourceDyadicSquareIncrementSum (P ω) T n
  let E (ω : Ω) := sourceDyadicMixedIncrementSum (M ω) (P ω) T n
  let L (ω : Ω) := sourceDyadicLeftNoiseSum (Z ω) (M ω) T n
  have htheta : IsStoppingTime F theta :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  have hML2 (t : ℝ≥0) : MemLp (fun ω => M ω t) 2 μ :=
    (generic_unstopped_source_random_clock_L2_mean μ F W hW p v X R I hX theta htheta t).1.sub
      (generic_unstopped_source_random_clock_L2_mean μ F W hW p v Y S J hY theta htheta t).1
  have hZL2 (t : ℝ≥0) : MemLp (fun ω => Z ω t) 2 μ := by
    have hx := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX theta htheta t).1
    have hy := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY theta htheta t).1
    apply MemLp.of_bound ((hx.sub hy).mono (F.le t) le_rfl).aestronglyMeasurable ((m:ℝ)+2)
    filter_upwards [unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m]
      with ω hω
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hω t
  have hQL1 : Integrable Q μ :=
    (unstopped_source_upper_clock_drift_energy_expectation_limit μ F W hW p v X R I Y S J hX hY m T).1 n
  have hCL1 : Integrable C μ :=
    ((unstopped_upper_reflection_positive_part_limit μ F W hW p v X R I Y S J hX hY m T).1 n).1
  have hNL1 : Integrable N μ := by
    apply integrable_finsetSum
    intro k _
    exact ((hML2 ((dyadicLeft T n k).val+dyadicStepWidth T n)).sub (hML2 (dyadicLeft T n k).val)).integrable_sq
  have hBL1 : Integrable B μ :=
    (unstopped_upper_clock_BV_square_expectation_zero μ F W hW p v X R I Y S J hX hY m T).1 n
  have hEL1 : Integrable E μ :=
    (unstopped_upper_clock_mixed_energy_zero μ F W hW p v X R I Y S J hX hY m T).1 n
  have hLL1 : Integrable L μ := by
    apply integrable_finsetSum
    intro k _
    let s := (dyadicLeft T n k).val
    let t := s+dyadicStepWidth T n
    have h := ((hZL2 s).integrable_mul ((hML2 t).sub (hML2 s))).const_mul 2
    change Integrable (fun ω : Ω => 2*(Z ω s*(M ω t-M ω s))) μ at h
    simpa only [mul_assoc] using h
  have hLE : (∫ ω : Ω,L ω ∂μ)=0 := by
    change (∫ ω : Ω,∑ k : Fin (2^n),2*Z ω (dyadicLeft T n k).val*
      (M ω ((dyadicLeft T n k).val+dyadicStepWidth T n)-M ω (dyadicLeft T n k).val) ∂μ)=0
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro k _
      let s := (dyadicLeft T n k).val
      let t := s+dyadicStepWidth T n
      have h := unstopped_upper_clock_physical_difference_noise_test μ F W hW p v X R I Y S J hX hY m
        s t (le_add_of_nonneg_right zero_le)
      have hI := (hZL2 s).integrable_mul ((hML2 t).sub (hML2 s))
      change (∫ ω : Ω,2*Z ω s*(M ω t-M ω s) ∂μ)=0
      have he : (fun ω : Ω => 2*Z ω s*(M ω t-M ω s))=(fun ω => 2*(Z ω s*(M ω t-M ω s))) := by
        funext ω;ring
      rw [he,integral_const_mul]
      change 2*(∫ ω : Ω,(X ω (boundedClock (theta ω) s)-Y ω (boundedClock (theta ω) s))*
        (M ω t-M ω s) ∂μ)=0
      change (∫ ω : Ω,(X ω (boundedClock (theta ω) s)-Y ω (boundedClock (theta ω) s))*
        (M ω t-M ω s) ∂μ)=0 at h
      rw [h,mul_zero]
    · intro k _
      let s := (dyadicLeft T n k).val
      let t := s+dyadicStepWidth T n
      have h := ((hZL2 s).integrable_mul ((hML2 t).sub (hML2 s))).const_mul 2
      change Integrable (fun ω : Ω => 2*(Z ω s*(M ω t-M ω s))) μ at h
      simpa only [mul_assoc] using h
  have hPath : (fun ω : Ω => (Z ω T)^2)=ᵐ[μ](fun ω => 2*Q ω+2*C ω+N ω+B ω+E ω+L ω) := by
    filter_upwards [unstopped_source_pair_clock_difference_equation p v μ F W X R I Y S J hX hY theta,
      hX.initial,hY.initial] with ω hEq hx0 hy0
    have hZero : Z ω 0=0 := by simp [Z,sourceCommonClockPath,boundedClock,hx0,hy0]
    have hEq' (t : ℝ≥0) :
        X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t)=
        actualTimePrimitive (unstoppedSourcePairProjectedDriftProfile p (X ω) (Y ω)) (boundedClock (theta ω) t)+
          (I ω (boundedClock (theta ω) t)-J ω (boundedClock (theta ω) t))+
          (R ω (boundedClock (theta ω) t)-S ω (boundedClock (theta ω) t)) := hEq t
    have h := source_pair_dyadic_square_decomposition (X ω) (Y ω) (R ω) (S ω) (I ω) (J ω)
      (unstoppedSourcePairProjectedDriftProfile p (X ω) (Y ω)) (theta ω) hEq' T n
    change (Z ω T)^2-(Z ω 0)^2=2*Q ω+2*C ω+N ω+B ω+E ω+L ω at h
    simpa only [hZero,show (0:ℝ)^2=0 by norm_num,sub_zero] using h
  have hAB : Integrable (fun ω : Ω => 2*Q ω+2*C ω) μ :=
    (hQL1.const_mul 2).add (hCL1.const_mul 2)
  have hABC : Integrable (fun ω : Ω => 2*Q ω+2*C ω+N ω) μ := hAB.add hNL1
  have hABCD : Integrable (fun ω : Ω => 2*Q ω+2*C ω+N ω+B ω) μ := hABC.add hBL1
  have hABCDE : Integrable (fun ω : Ω => 2*Q ω+2*C ω+N ω+B ω+E ω) μ := hABCD.add hEL1
  rw [integral_congr_ae hPath,integral_add hABCDE hLL1,integral_add hABCD hEL1,
    integral_add hABC hBL1,integral_add hAB hNL1,
    integral_add (hQL1.const_mul 2) (hCL1.const_mul 2),integral_const_mul,integral_const_mul,hLE,add_zero]
  have hNE : (∫ ω : Ω,N ω ∂μ)=(∫ ω : Ω,(M ω T)^2 ∂μ) :=
    unstopped_upper_clock_noise_dyadic_square_sum μ F W hW p v X R I Y S J hX hY m T n
  rw [hNE]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
