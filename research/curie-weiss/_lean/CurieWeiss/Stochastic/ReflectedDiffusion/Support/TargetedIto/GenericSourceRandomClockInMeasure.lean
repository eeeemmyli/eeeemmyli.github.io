module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceRandomClockPathwise
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                           
                                                                           
                                                                            
private theorem generic_stopped_source_grid_max_square_inmeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I) (T : ℝ≥0) :
    TendstoInMeasure μ (genericSourceGridMaxSquare p X W I T) atTop (fun _ => (0:ℝ)) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let η : ℝ≥0 := Real.toNNReal (Real.sqrt ε)
  have hη : 0<η := by exact_mod_cast Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr hε)
  have hηsq : (η:ℝ)^2=ε := by
    rw [show (η:ℝ)=Real.sqrt ε from Real.coe_toNNReal (Real.sqrt ε) (Real.sqrt_nonneg ε),Real.sq_sqrt hε.le]
  have hmax := generic_stopped_source_grid_error_uniform_probability μ F W hW p v X R I hSol T η hη
  have hnonneg (n : ℕ) (ω : Ω) : 0≤genericSourceGridMaxSquare p X W I T n ω :=
    (sq_nonneg (genericSourceGridError p X W I T n 0 ω)).trans
      (Finset.le_sup' (fun j => (genericSourceGridError p X W I T n j ω)^2)
        (Finset.mem_range.mpr (Nat.zero_lt_succ (2^n))))
  have he (n : ℕ) : {ω : Ω | ε≤dist (genericSourceGridMaxSquare p X W I T n ω) 0}=
      {ω : Ω | (η:ℝ)^2≤(Finset.range (2^n+1)).sup' Finset.nonempty_range_add_one
        (fun j => (genericSourceGridError p X W I T n j ω)^2)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hnonneg n ω),hηsq]
    rfl
  simpa only [he] using hmax

private theorem generic_stopped_source_random_clock_raw_inmeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) (T : ℝ≥0) :
    TendstoInMeasure μ (fun n => genericRawStoppedDyadicSum T n
      (fun η => min (firstZeroHit (X η)) (θ η))
      (fun q η => extendedSigma p (X η q.val)) W) atTop
      (fun ω => I ω (boundedClock (θ ω) T)) := by
  let τ (ω : Ω) : ℝ≥0∞ := firstZeroHit (X ω)
  let H (q : Icc 0 T) (ω : Ω) : ℝ := extendedSigma p (X ω q.val)
  have hτ := generic_firstZeroHit_isStoppingTime F X hSol.adaptedX
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  have hHN (q : Icc 0 T) : Measurable[F q.val] (H q) :=
    (generic_extendedSigma_continuous p).measurable.comp (hSol.adaptedX q.val)
  have hHL2 (q : Icc 0 T) : MemLp (H q) 2 μ := by
    apply MemLp.of_bound ((hHN q).mono (F.le q.val) le_rfl).aestronglyMeasurable C
    exact Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hCB (X ω q.val))
  have hRawL2 (n : ℕ) : MemLp (genericRawStoppedDyadicSum T n
      (fun η => min (τ η) (θ η)) H W) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n _ (hτ.min hθ) H hHN hHL2).1
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hRawL2 n).aestronglyMeasurable)).2
  intro ns hns
  have hmax := (generic_stopped_source_grid_max_square_inmeasure μ F W hW p v X R I hSol T).comp hns.tendsto_atTop
  obtain ⟨ss,hss,hAE⟩ := hmax.exists_seq_tendsto_ae
  refine ⟨ss,hss,?_⟩
  filter_upwards [hAE,generic_stopped_solution_clock_invariance μ F p v W X R I hSol]
    with ω hω hclock
  have hpath := generic_source_random_clock_pathwise_limit p X W I T θ ω
    (fun n => ns (ss n)) (hns.tendsto_atTop.comp hss.tendsto_atTop) hω
  have he : I ω (boundedClock (min (firstZeroHit (X ω)) (θ ω)) T)=I ω (boundedClock (θ ω) T) := by
    have h := (hclock (boundedClock (θ ω) T)).2
    rw [generic_source_nested_clock] at h
    exact h
  rw [he] at hpath
  exact hpath

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
