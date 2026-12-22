module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedDyadicCutoffIdentification
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericL2MomentLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericDeterministicCutoffCost
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                       
                                                            
                                                                            
private theorem generic_unstopped_solution_dyadic_increment_second_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) :
    ∃ C : ℝ,0<C ∧ ∀ (T : ℝ≥0) (k l r : ℕ),k≤l → l≤2^r →
      let S : ℝ≥0 := (k:ℝ≥0)*dyadicStepWidth T r;
      let U : ℝ≥0 := (l:ℝ≥0)*dyadicStepWidth T r;
      (∫ ω : Ω,(I ω U-I ω S)^2 ∂μ)≤C^2*((U:ℝ)-(S:ℝ)) := by
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  refine ⟨C,hC,?_⟩
  intro T k l r hkl hl
  by_cases hT : T=0
  · subst T
    simp only [dyadicStepWidth,zero_div,mul_zero,sub_self,zero_pow (by decide : (2:ℕ)≠0),integral_zero,mul_zero,le_refl]
  have hTp : 0<T := lt_of_le_of_ne (show (0:ℝ≥0)≤T from zero_le) (Ne.symm hT)
  let S : ℝ≥0 := (k:ℝ≥0)*dyadicStepWidth T r
  let U : ℝ≥0 := (l:ℝ≥0)*dyadicStepWidth T r
  let τ (ω : Ω) : ℝ≥0∞ := (∞:ℝ≥0∞)
  let H (q : Icc 0 T) (ω : Ω) : ℝ := extendedSigma p (X ω q.val)
  let f (n : ℕ) (ω : Ω) : ℝ := genericRawStoppedDyadicSum T (n+r)
    (fun η => min (τ η) (U:ℝ≥0∞)) H W ω
  let g (n : ℕ) (ω : Ω) : ℝ := genericRawStoppedDyadicSum T (n+r)
    (fun η => min (τ η) (S:ℝ≥0∞)) H W ω
  have hτ : IsStoppingTime F τ := generic_infinite_clock_isStoppingTime F
  have hHN (q : Icc 0 T) : Measurable[F q.val] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q.val)
  have hB : ∀ᵐ ω : Ω ∂μ,∀ q : Icc 0 T,|H q ω|≤C :=
    Filter.Eventually.of_forall (fun ω q => hCB (X ω q.val))
  have hSU : S≤U := mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) zero_le
  have hCost (n : ℕ) := generic_raw_deterministic_cutoff_L2_cost
    μ F W hW T S U hSU (n+r) τ hτ H hHN C hC.le hB
  have hf : Tendsto (fun n => eLpNorm (fun ω : Ω => f n ω-I ω U) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) :=
    generic_unstopped_solution_dyadic_cutoff_L2_identification μ F W hW p v X R I hSol T hTp l r hl
  have hg : Tendsto (fun n => eLpNorm (fun ω : Ω => g n ω-I ω S) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) :=
    generic_unstopped_solution_dyadic_cutoff_L2_identification μ F W hW p v X R I hSol T hTp k r (hkl.trans hl)
  have hdiff := generic_L2_difference_convergence μ f g (fun ω => I ω U) (fun ω => I ω S) hf hg
  have hTarget : MemLp (fun ω : Ω => I ω U-I ω S) 2 μ :=
    (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol U).1.sub
      (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol S).1
  have hm := generic_L2_limit_second_moment μ (fun n ω => f n ω-g n ω)
    (fun ω => I ω U-I ω S) (fun n => (hCost n).1) hTarget hdiff
  have hw : Tendsto (fun n : ℕ => (dyadicStepWidth T (n+r):ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Nat.cast_one,NNReal.coe_one,one_mul] using generic_dyadic_fraction_coarse_mesh_tendsto_zero T 1 r
  have hb : Tendsto (fun n : ℕ => C^2*((U:ℝ)-(S:ℝ)+(dyadicStepWidth T (n+r):ℝ)))
      atTop (𝓝 (C^2*((U:ℝ)-(S:ℝ)))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hw).const_mul (C^2)
  exact le_of_tendsto_of_tendsto hm hb (Filter.Eventually.of_forall (fun n => (hCost n).2))

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
