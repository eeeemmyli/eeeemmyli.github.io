module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedAllTimeIncrementBound
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericThreeTermSquareCost
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                       
                                                                
                                                                           
                                                                              
                                                                               
private theorem generic_unstopped_solution_all_time_cutoff_L2_identification
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I)
    (T s : ℝ≥0) (hs : s≤T) :
    Tendsto (fun n => eLpNorm (fun ω : Ω =>
      genericRawStoppedDyadicSum T n
        (fun η => min ((∞:ℝ≥0∞)) (s:ℝ≥0∞))
        (fun q η => extendedSigma p (X η q.val)) W ω-I ω s) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
  by_cases hT : T=0
  · have hs0 : s=0 := le_antisymm (hT ▸ hs) (show (0:ℝ≥0)≤s from zero_le)
    subst T
    subst s
    simpa only [genericRawStoppedDyadicSum,unstoppedNoiseSum,dyadicLeft,dyadicStepWidth,
      zero_div,mul_zero,zero_add,sub_self,mul_zero,ite_self,Finset.sum_const_zero] using hSol.integralLimit 0
  have hTp : 0<T := lt_of_le_of_ne (show (0:ℝ≥0)≤T from zero_le) (Ne.symm hT)
  let τ (ω : Ω) : ℝ≥0∞ := (∞:ℝ≥0∞)
  let H (q : Icc 0 T) (ω : Ω) : ℝ := extendedSigma p (X ω q.val)
  let A (u : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
    genericRawStoppedDyadicSum T n (fun η => min (τ η) (u:ℝ≥0∞)) H W ω
  have hτ : IsStoppingTime F τ := generic_infinite_clock_isStoppingTime F
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  obtain ⟨D,hD,hIcost⟩ :=
    generic_unstopped_solution_all_time_increment_second_moment_bound μ F W hW p v X R I hSol
  have hHN (q : Icc 0 T) : Measurable[F q.val] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q.val)
  have hB : ∀ᵐ ω : Ω ∂μ,∀ q : Icc 0 T,|H q ω|≤C :=
    Filter.Eventually.of_forall (fun ω q => hCB (X ω q.val))
  have hHL2 (q : Icc 0 T) : MemLp (H q) 2 μ := by
    apply MemLp.of_bound ((hHN q).mono (F.le q.val) le_rfl).aestronglyMeasurable C
    filter_upwards [hB] with ω hω
    simpa only [Real.norm_eq_abs] using hω q
  have hAL2 (u : ℝ≥0) (n : ℕ) : MemLp (A u n) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n _ (hτ.min_const u) H hHN hHL2).1
  have hIL2 (u : ℝ≥0) : MemLp (fun ω : Ω => I ω u) 2 μ :=
    (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol u).1
  apply generic_mean_square_to_L2_zero μ (fun n ω => A s n ω-I ω s)
    (fun n => (hAL2 s n).sub (hIL2 s))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k (r : ℕ) : ℕ := ⌊s/dyadicStepWidth T r⌋₊
  let a (r : ℕ) : ℝ≥0 := (k r:ℝ≥0)*dyadicStepWidth T r
  have hgeom := generic_dyadic_floor_approximation T s hTp hs
  have hgap : Tendsto (fun r => (s:ℝ)-(a r:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (s:ℝ)) atTop (𝓝 (s:ℝ))).sub
        (NNReal.continuous_coe.continuousAt.tendsto.comp hgeom.2.2)
  have hη : 0<ε/(12*(C^2+D^2+1)) := by positivity
  obtain ⟨r,hr⟩ := (hgap.eventually (gt_mem_nhds hη)).exists
  have has : a r≤s := hgeom.2.1 r
  have hgapcost : (C^2+D^2)*((s:ℝ)-(a r:ℝ))<ε/12 := by
    have hraw := (lt_div_iff₀ (by positivity : (0:ℝ)<12*(C^2+D^2+1))).1 hr
    have hn : 0≤(s:ℝ)-(a r:ℝ) := sub_nonneg.mpr (by exact_mod_cast has)
    nlinarith
  have hmshift := generic_unstopped_solution_dyadic_cutoff_L2_identification
    μ F W hW p v X R I hSol T hTp (k r) r (hgeom.1 r)
  have hmL2 : Tendsto (fun n => eLpNorm (fun ω : Ω => A (a r) n ω-I ω (a r)) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := (tendsto_add_atTop_iff_nat r).1 hmshift
  have hmMom : Tendsto (fun n => ∫ ω : Ω,(A (a r) n ω-I ω (a r))^2 ∂μ)
      atTop (𝓝 (0:ℝ)) := by
    have hm := generic_L2_limit_second_moment μ (fun n ω => A (a r) n ω-I ω (a r))
      (fun _ : Ω => (0:ℝ)) (fun n => (hAL2 (a r) n).sub (hIL2 (a r))) (MemLp.zero')
      (by simpa only [sub_zero] using hmL2)
    simpa only [zero_pow (by decide : (2:ℕ)≠0),integral_zero] using hm
  have hw : Tendsto (fun n : ℕ => (dyadicStepWidth T n:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Nat.cast_one,NNReal.coe_one,one_mul,Nat.add_zero] using
      generic_dyadic_fraction_coarse_mesh_tendsto_zero T 1 0
  have hζ : 0<ε/(12*(C^2+1)) := by positivity
  filter_upwards [hmMom.eventually (gt_mem_nhds (by positivity : (0:ℝ)<ε/12)),
    hw.eventually (gt_mem_nhds hζ)] with n hn hmsh
  have hmeshcost : C^2*(dyadicStepWidth T n:ℝ)<ε/12 := by
    have hraw := (lt_div_iff₀ (by positivity : (0:ℝ)<12*(C^2+1))).1 hmsh
    nlinarith [(dyadicStepWidth T n).coe_nonneg]
  have hCost := generic_raw_deterministic_cutoff_L2_cost μ F W hW T (a r) s has n τ hτ H hHN C hC.le hB
  have hsmall : (∫ ω : Ω,(A s n ω-I ω s)^2 ∂μ)<ε := by
    have h3 := generic_three_term_square_integral_cost μ
      (fun ω => A s n ω-A (a r) n ω) (fun ω => A (a r) n ω-I ω (a r))
      (fun ω => I ω (a r)-I ω s) hCost.1 ((hAL2 (a r) n).sub (hIL2 (a r)))
      ((hIL2 (a r)).sub (hIL2 s))
    have he : (fun ω : Ω => ((A s n ω-A (a r) n ω)+(A (a r) n ω-I ω (a r))+
        (I ω (a r)-I ω s))^2)=(fun ω => (A s n ω-I ω s)^2) := by funext ω;ring
    rw [he] at h3
    have hrev : (∫ ω : Ω,(I ω (a r)-I ω s)^2 ∂μ)≤D^2*((s:ℝ)-(a r:ℝ)) := by
      have heq : (fun ω : Ω => (I ω (a r)-I ω s)^2)=(fun ω => (I ω s-I ω (a r))^2) := by
        funext ω;ring
      rw [heq]
      exact hIcost (a r) s has
    nlinarith [h3,hCost.2,hrev,hgapcost,hmeshcost,hn]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun ω => sq_nonneg _))]
  exact hsmall

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
