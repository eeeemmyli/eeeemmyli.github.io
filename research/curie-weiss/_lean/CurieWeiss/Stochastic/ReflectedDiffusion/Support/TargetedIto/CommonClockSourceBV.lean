module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericDyadicBV
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockSourceEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockRegulatorL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                            
                                                                              
                                                                          
private def sourceCommonFiniteVariation
    (X I Y J : ContinuousPath) (θ : ℝ≥0∞) : ContinuousPath :=
  sourceCommonClockPath X θ-sourceCommonClockPath Y θ-
    (sourceCommonClockPath I θ-sourceCommonClockPath J θ)

private theorem stopped_source_common_clock_variation_bound
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J)
    (C : ℝ) (hC : 0≤C) (hCB : ∀ x : ℝ,|extendedDrift p x|≤C) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,
      sourceDyadicAbsIncrementSum (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)) T n≤
        2*C*(T:ℝ)+R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  filter_upwards [stopped_source_common_clock_difference_equation p v μ F W X R I Y S J hX hY,
    hX.physical,hY.physical,hX.regulatorInitial,hY.regulatorInitial,
    hX.regulatorMonotone,hY.regulatorMonotone] with ω hEq hx hy hr0 hs0 hr hs
  let H : ContinuousPath := ⟨fun q => CurieWeiss.exactDrift p.N (beta p) (X ω q)-
      CurieWeiss.exactDrift p.N (beta p) (Y ω q),
    ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp (X ω).continuous).sub
      ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp (Y ω).continuous)⟩
  have hHB (q : ℝ≥0) : |H q|≤2*C := by
    have hbx := hCB (X ω q)
    have hby := hCB (Y ω q)
    rw [extendedDrift,generic_physical_projection_agrees _ (hx q)] at hbx
    rw [extendedDrift,generic_physical_projection_agrees _ (hy q)] at hby
    exact (abs_sub _ _).trans (by linarith)
  have hP (t : ℝ≥0) : sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω) t=
      actualTimePrimitive H (boundedClock (θ ω) t)+
        sourceCommonClockPath (R ω) (θ ω) t-sourceCommonClockPath (S ω) (θ ω) t := by
    have h := hEq t
    change X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)-
      (I ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) t))=
      (∫ r in (0:ℝ)..(boundedClock (θ ω) t:ℝ),
        CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
          CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))+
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

private theorem stopped_source_common_clock_BV_square_expectation_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    (∀ n : ℕ,Integrable (fun ω => sourceDyadicSquareIncrementSum
      (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)) T n) μ) ∧
    Tendsto (fun n => ∫ ω : Ω,sourceDyadicSquareIncrementSum
      (sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)) T n ∂μ) atTop (𝓝 (0:ℝ)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let P (ω : Ω) := sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (θ ω)
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  obtain ⟨C,hC,hCB,hEnv⟩ := stopped_source_pair_variation_envelope_L2 μ F W hW p v
    X R I Y S J hX hY T
  let V (ω : Ω) : ℝ := 2*C*(T:ℝ)+R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T)
  have hVar : ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,sourceDyadicAbsIncrementSum (P ω) T n≤V ω :=
    stopped_source_common_clock_variation_bound p v μ F W X R I Y S J hX hY C hC.le hCB T
  have hV : ∀ᵐ ω : Ω ∂μ,0≤V ω := by
    filter_upwards [hVar] with ω hω
    exact (Finset.sum_nonneg (fun k _ => abs_nonneg _)).trans (hω 0)
  have hPmeas (t : ℝ≥0) : Measurable (fun ω : Ω => P ω t) := by
    have hx := generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t
    have hy := generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t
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
