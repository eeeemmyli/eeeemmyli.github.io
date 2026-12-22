module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceNoiseMoments
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Actual source-class L2 finite-sum characterization implies terminal L2,
integrability and zero mean, via genuine finite Brownian moments and norm
continuity. No expectation identity is assumed as a source-class premise. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem generic_L2_expectation_continuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Continuous (fun Z : Lp ℝ 2 μ => ∫ ω : Ω,Z ω ∂μ) := by
  have hOne : MemLp (fun _ : Ω => (1:ℝ)) 2 μ := memLp_const 1
  let oneLp : Lp ℝ 2 μ := hOne.toLp (fun _ : Ω => (1:ℝ))
  have he (Z : Lp ℝ 2 μ) : (∫ ω : Ω,Z ω ∂μ)=inner ℝ Z oneLp := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp] with ω hω
    change Z ω=inner ℝ (Z ω) ((hOne.toLp (fun _ : Ω => (1:ℝ))) ω)
    rw [hω,Real.inner_apply,mul_one]
  rw [show (fun Z : Lp ℝ 2 μ => ∫ ω : Ω,Z ω ∂μ)=(fun Z => inner ℝ Z oneLp) from funext he]
  exact continuous_id.inner continuous_const

private theorem generic_stopped_solution_integral_L2_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I) (T : ℝ≥0) :
    MemLp (fun ω : Ω => I ω T) 2 μ ∧
    Integrable (fun ω : Ω => I ω T) μ ∧ (∫ ω : Ω,I ω T ∂μ)=0 := by
  have hSn (n : ℕ) : MemLp (stoppedNoiseSum p X W T n) 2 μ :=
    (generic_stopped_source_noise_sum_L2_mean μ F W hW p X hSol.adaptedX T n).1
  have hI : MemLp (fun ω : Ω => I ω T) 2 μ :=
    Lp.memLp_of_cauchy_tendsto (by norm_num : (1:ℝ≥0∞)≤2) hSn (fun ω : Ω => I ω T) (hSol.integralLimit T)
  refine ⟨hI,hI.integrable (by norm_num),?_⟩
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hSn n).toLp (stoppedNoiseSum p X W T n)
  let Z : Lp ℝ 2 μ := hI.toLp (fun ω : Ω => I ω T)
  have he (n : ℕ) : eLpNorm (fun ω : Ω => Sn n ω-I ω T) 2 μ=
      eLpNorm (fun ω : Ω => stoppedNoiseSum p X W T n ω-I ω T) 2 μ :=
    eLpNorm_congr_ae ((hSn n).coeFn_toLp.sub Filter.EventuallyEq.rfl)
  letI : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  have hL : Tendsto Sn atTop (𝓝 Z) :=
    Lp.tendsto_Lp_of_tendsto_eLpNorm (fun ω : Ω => I ω T) hI
      (by
        change Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω => Sn n ω-I ω T) 2 μ) atTop (𝓝 (0:ℝ≥0∞))
        simpa only [he] using hSol.integralLimit T)
  have hEn (n : ℕ) : (∫ ω : Ω,Sn n ω ∂μ)=0 := by
    rw [integral_congr_ae (hSn n).coeFn_toLp]
    exact (generic_stopped_source_noise_sum_L2_mean μ F W hW p X hSol.adaptedX T n).2
  have hE := (generic_L2_expectation_continuous μ).continuousAt.tendsto.comp hL
  have hZero : Tendsto (fun n : ℕ => ∫ ω : Ω,Sn n ω ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [hEn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hMean : (∫ ω : Ω,Z ω ∂μ)=0 := tendsto_nhds_unique hE hZero
  rw [integral_congr_ae hI.coeFn_toLp] at hMean
  exact hMean

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
