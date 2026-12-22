module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericGridCutoffMartingale
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedIntegralMartingale
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                                              
                                                           
                                                                              
                                                                        
private theorem generic_unstopped_source_grid_error_martingale_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I) (T : ℝ≥0) (n : ℕ) :
    let u : ℝ≥0 := dyadicStepWidth T n;
    let P : ℕ → Ω → ℝ := fun j => genericRawStoppedDyadicSum T n
      (fun η => min ((∞:ℝ≥0∞)) (((j:ℝ≥0)*u : ℝ≥0):ℝ≥0∞))
      (fun q η => extendedSigma p (X η q.val)) W;
    let M : ℕ → Ω → ℝ := fun j ω => I ω ((j:ℝ≥0)*u)-P j ω;
    Martingale M (genericGridFiltration F u) μ ∧ ∀ j,MemLp (M j) 2 μ := by
  dsimp only
  let u : ℝ≥0 := dyadicStepWidth T n
  let t (j : ℕ) : ℝ≥0 := (j:ℝ≥0)*u
  let H (q : Icc 0 T) (ω : Ω) : ℝ := extendedSigma p (X ω q.val)
  let P (j : ℕ) := genericRawStoppedDyadicSum T n
    (fun η => min ((∞:ℝ≥0∞)) (t j:ℝ≥0∞)) H W
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  have hHN (q : Icc 0 T) : Measurable[F q.val] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q.val)
  have hB : ∀ᵐ ω : Ω ∂μ,∀ q : Icc 0 T,|H q ω|≤C :=
    Filter.Eventually.of_forall (fun ω q => hCB (X ω q.val))
  have hP := generic_raw_grid_cutoff_martingale_L2 μ F W hW T n
    (fun η => (∞:ℝ≥0∞)) (generic_infinite_clock_isStoppingTime F) H hHN C hC.le hB
  have hSource := generic_unstopped_solution_integral_martingale μ F W hW p v X R I hSol
  have hSample : Martingale (fun j ω => I ω (t j)) (genericGridFiltration F u) μ := by
    refine ⟨fun j => (hSol.adaptedI (t j)).stronglyMeasurable,?_⟩
    intro i j hij
    exact hSource.condExp_ae_eq (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le)
  refine ⟨hSample.sub hP.1,?_⟩
  intro j
  exact (generic_unstopped_solution_integral_L2_mean μ F W hW p v X R I hSol (t j)).1.sub (hP.2 j)

private theorem generic_raw_unstopped_grid_terminal_source_sum
    {Ω : Type*} (p : Parameters) (X W : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) :
    genericRawStoppedDyadicSum T n
      (fun η => min ((∞:ℝ≥0∞)) ((((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n : ℝ≥0):ℝ≥0∞))
      (fun q η => extendedSigma p (X η q.val)) W=unstoppedNoiseSum p X W T n := by
  have htotal : ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n=T := by
    exact actual_dyadic_clock_total T n
  rw [htotal]
  funext ω
  rw [←generic_raw_unstopped_source_sum_eq p X W T n ω]
  by_cases hT : T=0
  · subst T
    simp only [genericRawStoppedDyadicSum,unstoppedNoiseSum,dyadicLeft,dyadicStepWidth,
      zero_div,mul_zero,zero_add,sub_self,mul_zero,ite_self,Finset.sum_const_zero]
  have hu : 0<dyadicStepWidth T n := by
    unfold dyadicStepWidth
    exact div_pos (lt_of_le_of_ne (show (0:ℝ≥0)≤T from zero_le) (Ne.symm hT)) (by positivity)
  unfold genericRawStoppedDyadicSum
  apply Finset.sum_congr rfl
  intro k _
  have hleft : (dyadicLeft T n k).val<T := by
    calc
      _ < ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n :=
        mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hu
      _ = T := htotal
  have hleft' : ((dyadicLeft T n k).val:ℝ≥0∞)<(T:ℝ≥0∞) := by exact_mod_cast hleft
  simp only [lt_min_iff,hleft',and_true,ite_mul,zero_mul]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
