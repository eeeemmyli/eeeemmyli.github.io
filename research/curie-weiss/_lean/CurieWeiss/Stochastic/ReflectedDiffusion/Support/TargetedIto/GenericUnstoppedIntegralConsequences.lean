module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedRawInfinityMoments
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceIntegralConsequences
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Actual UNSTOPPED appendix source-class L2 characterization implies terminal L2,
integrability and zero mean, via genuine finite Brownian moments and norm
continuity. No expectation identity is assumed as a source-class premise. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem generic_unstopped_solution_integral_L2_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) (T : ℝ≥0) :
    MemLp (fun ω : Ω => I ω T) 2 μ ∧
    Integrable (fun ω : Ω => I ω T) μ ∧ (∫ ω : Ω,I ω T ∂μ)=0 := by
  have hSn (n : ℕ) : MemLp (unstoppedNoiseSum p X W T n) 2 μ :=
    (generic_unstopped_raw_infinity_noise_moments μ F W hW p X hSol.adaptedX T n).1
  have hI : MemLp (fun ω : Ω => I ω T) 2 μ :=
    Lp.memLp_of_cauchy_tendsto (by norm_num : (1:ℝ≥0∞)≤2) hSn (fun ω : Ω => I ω T) (hSol.integralLimit T)
  refine ⟨hI,hI.integrable (by norm_num),?_⟩
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hSn n).toLp (unstoppedNoiseSum p X W T n)
  let Z : Lp ℝ 2 μ := hI.toLp (fun ω : Ω => I ω T)
  have he (n : ℕ) : eLpNorm (fun ω : Ω => Sn n ω-I ω T) 2 μ=
      eLpNorm (fun ω : Ω => unstoppedNoiseSum p X W T n ω-I ω T) 2 μ :=
    eLpNorm_congr_ae ((hSn n).coeFn_toLp.sub Filter.EventuallyEq.rfl)
  letI : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  have hL : Tendsto Sn atTop (𝓝 Z) :=
    Lp.tendsto_Lp_of_tendsto_eLpNorm (fun ω : Ω => I ω T) hI
      (by
        change Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω => Sn n ω-I ω T) 2 μ) atTop (𝓝 (0:ℝ≥0∞))
        simpa only [he] using hSol.integralLimit T)
  have hEn (n : ℕ) : (∫ ω : Ω,Sn n ω ∂μ)=0 := by
    rw [integral_congr_ae (hSn n).coeFn_toLp]
    exact (generic_unstopped_raw_infinity_noise_moments μ F W hW p X hSol.adaptedX T n).2.1
  have hE := (generic_L2_expectation_continuous μ).continuousAt.tendsto.comp hL
  have hZero : Tendsto (fun n : ℕ => ∫ ω : Ω,Sn n ω ∂μ) atTop (𝓝 (0:ℝ)) := by
    simpa only [hEn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hMean : (∫ ω : Ω,Z ω ∂μ)=0 := tendsto_nhds_unique hE hZero
  rw [integral_congr_ae hI.coeFn_toLp] at hMean
  exact hMean

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
