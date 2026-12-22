module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedGridErrorMartingale
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericWeakSquareMaximal
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericL2MomentLimit
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                              
                                                                
                                                                         
private def genericUnstoppedSourceGridError
    {Ω : Type*} (p : Parameters) (X W I : Ω → ContinuousPath)
    (T : ℝ≥0) (n j : ℕ) (ω : Ω) : ℝ :=
  I ω ((j:ℝ≥0)*dyadicStepWidth T n)-genericRawStoppedDyadicSum T n
    (fun η => min ((∞:ℝ≥0∞)) ((((j:ℝ≥0)*dyadicStepWidth T n) : ℝ≥0):ℝ≥0∞))
    (fun q η => extendedSigma p (X η q.val)) W ω

private theorem generic_unstopped_source_grid_terminal_error_second_moment_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω : Ω,(genericUnstoppedSourceGridError p X W I T n (2^n) ω)^2 ∂μ)
      atTop (𝓝 (0:ℝ)) := by
  let f (n : ℕ) := genericUnstoppedSourceGridError p X W I T n (2^n)
  have hf (n : ℕ) : MemLp (f n) 2 μ :=
    (generic_unstopped_source_grid_error_martingale_L2 μ F W hW p v X R I hSol T n).2 (2^n)
  have htotal (n : ℕ) : ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n=T := by
    exact actual_dyadic_clock_total T n
  have he (n : ℕ) : f n=(fun ω : Ω => I ω T-unstoppedNoiseSum p X W T n ω) := by
    unfold f genericUnstoppedSourceGridError
    rw [generic_raw_unstopped_grid_terminal_source_sum p X W T n,htotal]
  have hn (n : ℕ) : eLpNorm (f n) 2 μ=eLpNorm (fun ω : Ω => unstoppedNoiseSum p X W T n ω-I ω T) 2 μ := by
    rw [he]
    have heq : (fun ω : Ω => I ω T-unstoppedNoiseSum p X W T n ω)=
        -(fun ω => unstoppedNoiseSum p X W T n ω-I ω T) := by
      funext ω
      simp only [Pi.neg_apply]
      ring
    rw [heq,eLpNorm_neg]
  have hc : Tendsto (fun n => eLpNorm (fun ω : Ω => f n ω-0) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [sub_zero,hn] using hSol.integralLimit T
  have hm := generic_L2_limit_second_moment μ f (fun _ : Ω => (0:ℝ)) hf MemLp.zero' hc
  simpa only [zero_pow (by decide : (2:ℕ)≠0),integral_zero] using hm

private theorem generic_unstopped_source_grid_error_uniform_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) (T : ℝ≥0)
    (η : ℝ≥0) (hη : 0<η) :
    Tendsto (fun n => μ {ω : Ω | (η:ℝ)^2≤
      (Finset.range (2^n+1)).sup' Finset.nonempty_range_add_one
        (fun j => (genericUnstoppedSourceGridError p X W I T n j ω)^2)}) atTop (𝓝 (0:ℝ≥0∞)) := by
  let E (n : ℕ) : Set Ω := {ω : Ω | (η:ℝ)^2≤
      (Finset.range (2^n+1)).sup' Finset.nonempty_range_add_one
        (fun j => (genericUnstoppedSourceGridError p X W I T n j ω)^2)}
  have hmax (n : ℕ) : (η:ℝ≥0∞)^2*μ (E n)≤
      ENNReal.ofReal (∫ ω : Ω,(genericUnstoppedSourceGridError p X W I T n (2^n) ω)^2 ∂μ) := by
    have hM := generic_unstopped_source_grid_error_martingale_L2 μ F W hW p v X R I hSol T n
    exact generic_discrete_L2_martingale_weak_square_maximal μ
      (genericGridFiltration F (dyadicStepWidth T n)) (genericUnstoppedSourceGridError p X W I T n) hM.1 hM.2 η (2^n)
  have hEnd := generic_unstopped_source_grid_terminal_error_second_moment_zero μ F W hW p v X R I hSol T
  have hOf : Tendsto (fun n => ENNReal.ofReal
      (∫ ω : Ω,(genericUnstoppedSourceGridError p X W I T n (2^n) ω)^2 ∂μ)) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hEnd
  have hw : Tendsto (fun n => (η:ℝ≥0∞)^2*μ (E n)) atTop (𝓝 (0:ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOf (fun n => bot_le) hmax
  have hη0 : (η:ℝ≥0∞)^2≠0 := pow_ne_zero 2 (by exact_mod_cast ne_of_gt hη)
  have hηtop : (η:ℝ≥0∞)^2≠∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hInv := ENNReal.Tendsto.const_mul hw (Or.inr (ENNReal.inv_ne_top.mpr hη0))
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel hη0 hηtop,one_mul,mul_zero] using hInv

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
