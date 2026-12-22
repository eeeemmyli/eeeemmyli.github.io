module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedDyadicIncrementBound
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericDyadicFloorApproximation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSquareFatouBound
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                       
                                                              
                                                                             
                                                                            
private theorem generic_unstopped_solution_all_time_increment_second_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) :
    ∃ C : ℝ,0<C ∧ ∀ s t : ℝ≥0,s≤t →
      (∫ ω : Ω,(I ω t-I ω s)^2 ∂μ)≤C^2*((t:ℝ)-(s:ℝ)) := by
  obtain ⟨C,hC,hgrid⟩ :=
    generic_unstopped_solution_dyadic_increment_second_moment_bound μ F W hW p v X R I hSol
  refine ⟨C,hC,?_⟩
  intro s t hst
  by_cases ht : t=0
  · have hs : s=0 := le_antisymm (ht ▸ hst) (show (0:ℝ≥0)≤s from zero_le)
    subst t
    subst s
    simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),integral_zero,mul_zero,le_refl]
  have htp : 0<t := lt_of_le_of_ne (show (0:ℝ≥0)≤t from zero_le) (Ne.symm ht)
  let k (n : ℕ) : ℕ := ⌊s/dyadicStepWidth t n⌋₊
  let a (n : ℕ) : ℝ≥0 := (k n:ℝ≥0)*dyadicStepWidth t n
  have hgeom := generic_dyadic_floor_approximation t s htp hst
  have htotal (n : ℕ) : ((2^n:ℕ):ℝ≥0)*dyadicStepWidth t n=t := by
    exact actual_dyadic_clock_total t n
  have hbound (n : ℕ) : (∫ ω : Ω,(I ω t-I ω (a n))^2 ∂μ)≤
      C^2*((t:ℝ)-(a n:ℝ)) := by
    have h := hgrid t (k n) (2^n) n (hgeom.1 n) le_rfl
    simpa only [htotal] using h
  have hMem (q : ℝ≥0) : MemLp (fun ω : Ω => I ω q) 2 μ :=
    (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol q).1
  have hcont : ∀ᵐ ω : Ω ∂μ,Tendsto (fun n => I ω t-I ω (a n)) atTop (𝓝 (I ω t-I ω s)) := by
    apply Filter.Eventually.of_forall
    intro ω
    exact tendsto_const_nhds.sub ((I ω).continuous.continuousAt.tendsto.comp hgeom.2.2)
  have hcoef : Tendsto (fun n => C^2*((t:ℝ)-(a n:ℝ))) atTop (𝓝 (C^2*((t:ℝ)-(s:ℝ)))) :=
    (tendsto_const_nhds.sub (NNReal.continuous_coe.continuousAt.tendsto.comp hgeom.2.2)).const_mul (C^2)
  exact generic_square_fatou_bound μ (fun n ω => I ω t-I ω (a n)) (fun ω => I ω t-I ω s)
    (fun n => (hMem t).sub (hMem (a n))) ((hMem t).sub (hMem s)) hcont
    (fun n => C^2*((t:ℝ)-(a n:ℝ))) (C^2*((t:ℝ)-(s:ℝ))) hcoef hbound

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
