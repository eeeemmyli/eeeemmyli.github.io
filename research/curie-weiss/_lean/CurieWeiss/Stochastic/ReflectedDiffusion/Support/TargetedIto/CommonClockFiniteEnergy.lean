module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockMixedEnergy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockDriftEnergy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockReflectionExpectation
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                         
                                                                            
                                                                       
private def sourceDyadicLeftNoiseSum (Z M : ContinuousPath) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n),2*Z (dyadicLeft T n k).val*
    (M ((dyadicLeft T n k).val+dyadicStepWidth T n)-M (dyadicLeft T n k).val)

private theorem source_pair_dyadic_square_decomposition
    (X Y R S I J G : ContinuousPath) (theta : ℝ≥0∞)
    (hEq : ∀ t : ℝ≥0,
      X (boundedClock theta t)-Y (boundedClock theta t)=
      actualTimePrimitive G (boundedClock theta t)+
        (I (boundedClock theta t)-J (boundedClock theta t))+
        (R (boundedClock theta t)-S (boundedClock theta t)))
    (T : ℝ≥0) (n : ℕ) :
    let Z := sourceCommonClockPath X theta-sourceCommonClockPath Y theta;
    let M := sourceCommonClockPath I theta-sourceCommonClockPath J theta;
    let P := sourceCommonFiniteVariation X I Y J theta;
    (Z T)^2-(Z 0)^2=
      2*sourceWeightedClockPrimitiveSum (X-Y) G theta T n+
      2*sourceReflectionDifferenceSum (sourceCommonClockPath X theta) (sourceCommonClockPath Y theta)
        (sourceCommonClockPath R theta) (sourceCommonClockPath S theta) T n+
      sourceDyadicSquareIncrementSum M T n+sourceDyadicSquareIncrementSum P T n+
      sourceDyadicMixedIncrementSum M P T n+sourceDyadicLeftNoiseSum Z M T n := by
  dsimp only
  let Z := sourceCommonClockPath X theta-sourceCommonClockPath Y theta
  let M := sourceCommonClockPath I theta-sourceCommonClockPath J theta
  let P := sourceCommonFiniteVariation X I Y J theta
  let A (t : ℝ≥0) := actualTimePrimitive G (boundedClock theta t)
  let U := sourceCommonClockPath R theta
  let V := sourceCommonClockPath S theta
  have hZ (t : ℝ≥0) : Z t=A t+M t+(U t-V t) := hEq t
  have hP (t : ℝ≥0) : P t=A t+(U t-V t) := by
    change Z t-M t=A t+(U t-V t)
    rw [hZ]
    ring
  let Zsq : ContinuousPath := ⟨fun t => (Z t)^2,Z.continuous.pow 2⟩
  have htel := actual_dyadic_continuous_increment_sum T n Zsq
  change (∑ k : Fin (2^n),((Z ((dyadicLeft T n k).val+dyadicStepWidth T n))^2-
    (Z (dyadicLeft T n k).val)^2))=(Z T)^2-(Z 0)^2 at htel
  rw [←htel]
  unfold sourceWeightedClockPrimitiveSum sourceReflectionDifferenceSum sourceDyadicSquareIncrementSum
    sourceDyadicMixedIncrementSum sourceDyadicLeftNoiseSum
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let s := (dyadicLeft T n k).val
  let t := s+dyadicStepWidth T n
  change (Z t)^2-(Z s)^2=
    2*(Z s*(A t-A s))+2*(Z s*((U t-U s)-(V t-V s)))+
    (M t-M s)^2+(P t-P s)^2+2*(M t-M s)*(P t-P s)+2*Z s*(M t-M s)
  rw [hZ t,hZ s,hP t,hP s]
  ring

private theorem stopped_source_common_clock_finite_energy_identity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) (n : ℕ) :
    let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let Z : Ω → ContinuousPath := fun ω => sourceCommonClockPath (X ω) (theta ω)-sourceCommonClockPath (Y ω) (theta ω);
    let M : Ω → ContinuousPath := fun ω => sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω);
    let P : Ω → ContinuousPath := fun ω => sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω);
    (∫ ω : Ω,(Z ω T)^2 ∂μ)=
      2*(∫ ω : Ω,sourceWeightedClockPrimitiveSum (X ω-Y ω)
        (sourcePairDriftProfile p (X ω) (Y ω)) (theta ω) T n ∂μ)+
      2*(∫ ω : Ω,actualCommonClockReflectionSum X Y R S T n ω ∂μ)+
      (∫ ω : Ω,(M ω T)^2 ∂μ)+
      (∫ ω : Ω,sourceDyadicSquareIncrementSum (P ω) T n ∂μ)+
      (∫ ω : Ω,sourceDyadicMixedIncrementSum (M ω) (P ω) T n ∂μ) := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let Z (ω : Ω) : ContinuousPath := sourceCommonClockPath (X ω) (theta ω)-sourceCommonClockPath (Y ω) (theta ω)
  let M (ω : Ω) : ContinuousPath := sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω)
  let P (ω : Ω) : ContinuousPath := sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω)
  let Q (ω : Ω) := sourceWeightedClockPrimitiveSum (X ω-Y ω)
    (sourcePairDriftProfile p (X ω) (Y ω)) (theta ω) T n
  let C := actualCommonClockReflectionSum X Y R S T n
  let N (ω : Ω) := sourceDyadicSquareIncrementSum (M ω) T n
  let B (ω : Ω) := sourceDyadicSquareIncrementSum (P ω) T n
  let E (ω : Ω) := sourceDyadicMixedIncrementSum (M ω) (P ω) T n
  let L (ω : Ω) := sourceDyadicLeftNoiseSum (Z ω) (M ω) T n
  have htheta : IsStoppingTime F theta :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hML2 (t : ℝ≥0) : MemLp (fun ω => M ω t) 2 μ :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX theta htheta t).1.sub
      (generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY theta htheta t).1
  have hZL2 (t : ℝ≥0) : MemLp (fun ω => Z ω t) 2 μ := by
    have hx := (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX theta htheta t).1
    have hy := (generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY theta htheta t).1
    apply MemLp.of_bound ((hx.sub hy).mono (F.le t) le_rfl).aestronglyMeasurable 1
    filter_upwards [hX.physical,hY.physical] with ω hxP hyP
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have ha := hxP (boundedClock (theta ω) t)
    have hb := hyP (boundedClock (theta ω) t)
    change -1≤X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t) ∧
      X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t)≤1
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hQL1 : Integrable Q μ :=
    (stopped_source_common_clock_drift_energy_expectation_limit μ F W hW p v X R I Y S J hX hY T).1 n
  have hCL1 : Integrable C μ :=
    ((actual_common_clock_reflection_positive_part_limit μ F W hW p v X R I Y S J hX hY T).1 n).1
  have hNL1 : Integrable N μ := by
    apply integrable_finsetSum
    intro k _
    exact ((hML2 ((dyadicLeft T n k).val+dyadicStepWidth T n)).sub (hML2 (dyadicLeft T n k).val)).integrable_sq
  have hBL1 : Integrable B μ :=
    (stopped_source_common_clock_BV_square_expectation_zero μ F W hW p v X R I Y S J hX hY T).1 n
  have hEL1 : Integrable E μ :=
    (stopped_source_common_clock_mixed_energy_zero μ F W hW p v X R I Y S J hX hY T).1 n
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
      have h := generic_common_clock_physical_difference_noise_test μ F W hW p v X R I Y S J hX hY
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
    filter_upwards [stopped_source_common_clock_difference_equation p v μ F W X R I Y S J hX hY,
      hX.initial,hY.initial] with ω hEq hx0 hy0
    have hZero : Z ω 0=0 := by simp [Z,sourceCommonClockPath,boundedClock,hx0,hy0]
    have hEq' (t : ℝ≥0) :
        X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t)=
        actualTimePrimitive (sourcePairDriftProfile p (X ω) (Y ω)) (boundedClock (theta ω) t)+
          (I ω (boundedClock (theta ω) t)-J ω (boundedClock (theta ω) t))+
          (R ω (boundedClock (theta ω) t)-S ω (boundedClock (theta ω) t)) := hEq t
    have h := source_pair_dyadic_square_decomposition (X ω) (Y ω) (R ω) (S ω) (I ω) (J ω)
      (sourcePairDriftProfile p (X ω) (Y ω)) (theta ω) hEq' T n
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
    generic_common_clock_noise_dyadic_square_sum μ F W hW p v X R I Y S J hX hY T n
  rw [hNE]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
