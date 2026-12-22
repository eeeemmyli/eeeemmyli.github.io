module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawRandomClockPrefix
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceGridUniformProbability
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourcePostHitConstancy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                              
                                                                    
private def genericSourceGridMaxSquare
    {Ω : Type*} (p : Parameters) (X W I : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (2^n+1)).sup' Finset.nonempty_range_add_one
    (fun j => (genericSourceGridError p X W I T n j ω)^2)

private theorem generic_source_random_clock_pathwise_limit
    {Ω : Type*} (p : Parameters) (X W I : Ω → ContinuousPath) (T : ℝ≥0)
    (θ : Ω → ℝ≥0∞) (ω : Ω) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hmax : Tendsto (fun n => genericSourceGridMaxSquare p X W I T (d n) ω) atTop (𝓝 (0:ℝ))) :
    Tendsto (fun n => genericRawStoppedDyadicSum T (d n)
      (fun η => min (firstZeroHit (X η)) (θ η))
      (fun q η => extendedSigma p (X η q.val)) W ω)
      atTop (𝓝 (I ω (boundedClock (min (firstZeroHit (X ω)) (θ ω)) T))) := by
  let κ : ℝ≥0∞ := min (firstZeroHit (X ω)) (θ ω)
  let q : ℝ≥0 := boundedClock κ T
  have hprefix (n : ℕ) := generic_raw_random_clock_prefix_endpoint T (d n)
    (fun η => firstZeroHit (X η)) θ (fun q η => extendedSigma p (X η q.val)) W ω
  let m (n : ℕ) : ℕ := (hprefix n).choose
  have hm (n : ℕ) := (hprefix n).choose_spec
  let r (n : ℕ) : ℝ≥0 := (m n:ℝ≥0)*dyadicStepWidth T (d n)
  have hw : Tendsto (fun n => (dyadicStepWidth T (d n):ℝ)) atTop (𝓝 (0:ℝ)) := by
    have h := generic_dyadic_fraction_coarse_mesh_tendsto_zero T 1 0
    have h' : Tendsto (fun n => (dyadicStepWidth T n:ℝ)) atTop (𝓝 (0:ℝ)) := by
      simpa only [Nat.cast_one,NNReal.coe_one,one_mul,Nat.add_zero] using h
    exact h'.comp hd
  have hr : Tendsto r atTop (𝓝 q) := by
    apply NNReal.tendsto_coe.mp
    have hu : Tendsto (fun n => (q:ℝ)+(dyadicStepWidth T (d n):ℝ)) atTop (𝓝 (q:ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hw
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => by exact_mod_cast (hm n).2.2.1)
      (fun n => by exact_mod_cast (hm n).2.2.2)
  let e (n : ℕ) : ℝ := genericSourceGridError p X W I T (d n) (m n) ω
  have he2 (n : ℕ) : (e n)^2≤genericSourceGridMaxSquare p X W I T (d n) ω := by
    exact Finset.le_sup' (fun j => (genericSourceGridError p X W I T (d n) j ω)^2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm n).1))
  have he : Tendsto e atTop (𝓝 (0:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hmax.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
    rw [Real.dist_eq,sub_zero]
    nlinarith [he2 n,abs_nonneg (e n),sq_abs (e n)]
  have hI := (I ω).continuous.continuousAt.tendsto.comp hr
  have hlim := hI.sub he
  simp only [sub_zero] at hlim
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro n
  change I ω (r n)-e n=_
  have hEq := (hm n).2.1
  dsimp only [e,genericSourceGridError,r]
  rw [hEq]
  ring

private theorem generic_source_nested_clock (τ θ : ℝ≥0∞) (T : ℝ≥0) :
    boundedClock τ (boundedClock θ T)=boundedClock (min τ θ) T := by
  apply ENNReal.coe_injective
  change (boundedStopClock τ (boundedStopClock θ T):ℝ≥0∞)=
    (boundedStopClock (min τ θ) T:ℝ≥0∞)
  rw [boundedStopClock_coe,boundedStopClock_coe,boundedStopClock_coe]
  simp only [min_assoc,min_left_comm,min_comm]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
