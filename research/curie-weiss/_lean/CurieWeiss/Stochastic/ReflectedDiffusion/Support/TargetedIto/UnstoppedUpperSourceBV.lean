module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericDyadicBV
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedProjectedClockEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperClockRegulatorL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockSourceBV
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                                                   
                                                                              
                                                                          
private theorem unstopped_upper_clock_variation_bound
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hCB : ∀ x : ℝ,|extendedDrift p x|≤C) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,
      sourceDyadicAbsIncrementSum (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)) T n≤
        2*C*(T:ℝ)+R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  filter_upwards [unstopped_source_pair_clock_difference_equation p v μ F W X R I Y S J hX hY θ,
    hX.regulatorInitial,hY.regulatorInitial,hX.regulatorMonotone,hY.regulatorMonotone]
    with ω hEq hr0 hs0 hr hs
  let H := unstoppedSourcePairProjectedDriftProfile p (X ω) (Y ω)
  have hHB (q : ℝ≥0) : |H q|≤2*C := by
    change |extendedDrift p (X ω q)-extendedDrift p (Y ω q)|≤2*C
    exact (abs_sub _ _).trans (by linarith [hCB (X ω q),hCB (Y ω q)])
  have hP (t : ℝ≥0) : sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω) t=
      actualTimePrimitive H (boundedClock (θ ω) t)+
        sourceCommonClockPath (R ω) (θ ω) t-sourceCommonClockPath (S ω) (θ ω) t := by
    have h := hEq t
    change X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)-
      (I ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) t))=
      actualTimePrimitive H (boundedClock (θ ω) t)+
        R ω (boundedClock (θ ω) t)-S ω (boundedClock (θ ω) t)
    linarith [h]
  intro n
  exact stopped_primitive_pair_regulator_variation_bound H
    (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω))
    (sourceCommonClockPath (R ω) (θ ω)) (sourceCommonClockPath (S ω) (θ ω))
    (θ ω) (2*C) (by positivity) hHB
    (source_common_clock_initial (R ω) (θ ω) hr0)
    (source_common_clock_initial (S ω) (θ ω) hs0)
    (source_common_clock_monotone (R ω) (θ ω) hr)
    (source_common_clock_monotone (S ω) (θ ω) hs) hP T n

private theorem unstopped_upper_clock_BV_square_expectation_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    (∀ n : ℕ,Integrable (fun ω => sourceDyadicSquareIncrementSum
      (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)) T n) μ) ∧
    Tendsto (fun n => ∫ ω : Ω,sourceDyadicSquareIncrementSum
      (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)) T n ∂μ) atTop (𝓝 (0:ℝ)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  let P (ω : Ω) := sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  obtain ⟨C,hC,hCB,hRL2,hSL2,hEnv⟩ := unstopped_source_upper_clock_regulator_pair_L2 μ F W hW p v
    X R I Y S J hX hY m T
  let V (ω : Ω) : ℝ := 2*C*(T:ℝ)+R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T)
  have hVar : ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,sourceDyadicAbsIncrementSum (P ω) T n≤V ω :=
    unstopped_upper_clock_variation_bound p v μ F W X R I Y S J hX hY m C hC.le hCB T
  have hV : ∀ᵐ ω : Ω ∂μ,0≤V ω := by
    filter_upwards [hVar] with ω hω
    exact (Finset.sum_nonneg (fun k _ => abs_nonneg _)).trans (hω 0)
  have hPmeas (t : ℝ≥0) : Measurable (fun ω : Ω => P ω t) := by
    have hx := generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t
    have hy := generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t
    exact (((hx.1.sub hy.1).sub (hx.2.2.sub hy.2.2)).mono (F.le t) le_rfl)
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun ω => sourceDyadicSquareIncrementSum (P ω) T n) μ := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro k _
    exact ((hPmeas ((dyadicLeft T n k).val+dyadicStepWidth T n)).sub
      (hPmeas (dyadicLeft T n k).val)).pow_const 2
  have hBd (n : ℕ) : ∀ᵐ ω : Ω ∂μ,‖sourceDyadicSquareIncrementSum (P ω) T n‖≤(V ω)^2 := by
    filter_upwards [hVar,hV] with ω hv hnonneg
    have h := continuous_dyadic_square_bound_of_variation (P ω) T (V ω) hnonneg n (hv n)
    simpa only [Real.norm_eq_abs,abs_of_nonneg
      (show 0≤sourceDyadicSquareIncrementSum (P ω) T n from Finset.sum_nonneg (fun k _ => sq_nonneg _))] using h
  have hLim : ∀ᵐ ω : Ω ∂μ,Tendsto (sourceDyadicSquareIncrementSum (P ω) T) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hVar,hV] with ω hv hnonneg
    exact continuous_dyadic_square_tendsto_zero_of_variation (P ω) T (V ω) hnonneg hv
  have hInt : Integrable (fun ω : Ω => (V ω)^2) μ := hEnv.integrable_sq
  refine ⟨fun n => hInt.mono' (hMeas n) (hBd n),?_⟩
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun ω : Ω => (V ω)^2) hMeas hInt hBd hLim

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
