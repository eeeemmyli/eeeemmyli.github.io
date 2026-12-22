module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockSourceBV
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCommonClockNoiseEnergy
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                          
                                                                            
                                                                         
private def sourceDyadicMixedIncrementSum (M P : ContinuousPath) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n),2*(M ((dyadicLeft T n k).val+dyadicStepWidth T n)-M (dyadicLeft T n k).val)*
    (P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val)

private theorem source_young_mixed_cost (a b η : ℝ) (hη : 0<η) :
    2*|a*b|≤η*a^2+η⁻¹*b^2 := by
  calc
    _ ≤ (η^2*a^2+b^2)/η := (le_div_iff₀ hη).mpr (by
      have h := sq_nonneg (η*|a|-|b|)
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
      rw [abs_mul]
      nlinarith [h])
    _ = η*a^2+η⁻¹*b^2 := by field_simp [ne_of_gt hη]

private theorem source_dyadic_mixed_abs_cost
    (M P : ContinuousPath) (T : ℝ≥0) (n : ℕ) (η : ℝ) (hη : 0<η) :
    |sourceDyadicMixedIncrementSum M P T n|≤
      η*sourceDyadicSquareIncrementSum M T n+η⁻¹*sourceDyadicSquareIncrementSum P T n := by
  unfold sourceDyadicMixedIncrementSum
  calc
    _ ≤ ∑ k : Fin (2^n),|2*(M ((dyadicLeft T n k).val+dyadicStepWidth T n)-M (dyadicLeft T n k).val)*
        (P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (2^n),(η*(M ((dyadicLeft T n k).val+dyadicStepWidth T n)-M (dyadicLeft T n k).val)^2+
        η⁻¹*(P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val)^2) := by
      apply Finset.sum_le_sum
      intro k _
      have h := source_young_mixed_cost
        (M ((dyadicLeft T n k).val+dyadicStepWidth T n)-M (dyadicLeft T n k).val)
        (P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val) η hη
      simpa only [mul_assoc,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] using h
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum];rfl

private theorem stopped_source_common_clock_BV_endpoint_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (t : ℝ≥0) :
    let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    MemLp (fun ω => sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω) t) 2 μ := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have htheta : IsStoppingTime F theta :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hx := generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX theta htheta t
  have hy := generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY theta htheta t
  have hZmeas : Measurable (fun ω => X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t)) :=
    (hx.1.sub hy.1).mono (F.le t) le_rfl
  have hZL2 : MemLp (fun ω => X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t)) 2 μ := by
    apply MemLp.of_bound hZmeas.aestronglyMeasurable 1
    filter_upwards [hX.physical,hY.physical] with ω hxP hyP
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have ha := hxP (boundedClock (theta ω) t)
    have hb := hyP (boundedClock (theta ω) t)
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hML2 := (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX theta htheta t).1.sub
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY theta htheta t).1
  exact hZL2.sub hML2

private theorem stopped_source_common_clock_mixed_energy_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let M : Ω → ContinuousPath := fun ω => sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω);
    let P : Ω → ContinuousPath := fun ω => sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω);
    (∀ n : ℕ,Integrable (fun ω => sourceDyadicMixedIncrementSum (M ω) (P ω) T n) μ) ∧
    Tendsto (fun n : ℕ => ∫ ω : Ω,|sourceDyadicMixedIncrementSum (M ω) (P ω) T n| ∂μ)
      atTop (𝓝 (0:ℝ)) := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let M (ω : Ω) : ContinuousPath := sourceCommonClockPath (I ω) (theta ω)-sourceCommonClockPath (J ω) (theta ω)
  let P (ω : Ω) : ContinuousPath := sourceCommonFiniteVariation (X ω) (I ω) (Y ω) (J ω) (theta ω)
  have htheta : IsStoppingTime F theta :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hML2 (t : ℝ≥0) : MemLp (fun ω => M ω t) 2 μ :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX theta htheta t).1.sub
      (generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY theta htheta t).1
  have hPL2 (t : ℝ≥0) : MemLp (fun ω => P ω t) 2 μ :=
    stopped_source_common_clock_BV_endpoint_L2 μ F W hW p v X R I Y S J hX hY t
  have hMixedInt (n : ℕ) : Integrable (fun ω => sourceDyadicMixedIncrementSum (M ω) (P ω) T n) μ := by
    apply integrable_finsetSum
    intro k _
    let s := (dyadicLeft T n k).val
    let t := s+dyadicStepWidth T n
    have h := (((hML2 t).sub (hML2 s)).integrable_mul ((hPL2 t).sub (hPL2 s))).const_mul 2
    change Integrable (fun ω : Ω => 2*((M ω t-M ω s)*(P ω t-P ω s))) μ at h
    simpa only [mul_assoc] using h
  have hNoiseInt (n : ℕ) : Integrable (fun ω => sourceDyadicSquareIncrementSum (M ω) T n) μ := by
    apply integrable_finsetSum
    intro k _
    exact ((hML2 ((dyadicLeft T n k).val+dyadicStepWidth T n)).sub (hML2 (dyadicLeft T n k).val)).integrable_sq
  have hBV := stopped_source_common_clock_BV_square_expectation_zero μ F W hW p v X R I Y S J hX hY T
  let K : ℝ := ∫ ω : Ω,(M ω T)^2 ∂μ
  have hK : 0≤K := integral_nonneg (fun ω => sq_nonneg _)
  have hNoiseEq (n : ℕ) : (∫ ω : Ω,sourceDyadicSquareIncrementSum (M ω) T n ∂μ)=K :=
    generic_common_clock_noise_dyadic_square_sum μ F W hW p v X R I Y S J hX hY T n
  have hCost (n : ℕ) (η : ℝ) (hη : 0<η) :
      (∫ ω : Ω,|sourceDyadicMixedIncrementSum (M ω) (P ω) T n| ∂μ)≤
      η*K+η⁻¹*(∫ ω : Ω,sourceDyadicSquareIncrementSum (P ω) T n ∂μ) := by
    have hRight : Integrable (fun ω : Ω =>
        η*sourceDyadicSquareIncrementSum (M ω) T n+
        η⁻¹*sourceDyadicSquareIncrementSum (P ω) T n) μ :=
      ((hNoiseInt n).const_mul η).add ((hBV.1 n).const_mul η⁻¹)
    have h := integral_mono_ae (hMixedInt n).abs hRight
      (Filter.Eventually.of_forall (fun ω => source_dyadic_mixed_abs_cost (M ω) (P ω) T n η hη))
    rw [integral_add ((hNoiseInt n).const_mul η) ((hBV.1 n).const_mul η⁻¹),
      integral_const_mul,integral_const_mul,hNoiseEq n] at h
    exact h
  refine ⟨hMixedInt,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(2*(K+1))
  have hη : 0<η := by dsimp only [η];positivity
  have hηK : η*K<ε/2 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<2*(K+1))]
    nlinarith
  have hSmall : Tendsto (fun n : ℕ => η⁻¹*(∫ ω : Ω,sourceDyadicSquareIncrementSum (P ω) T n ∂μ))
      atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hBV.2
  filter_upwards [hSmall.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (integral_nonneg (fun ω => abs_nonneg (sourceDyadicMixedIncrementSum (M ω) (P ω) T n)))]
  exact (hCost n η hη).trans_lt (by linarith)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
