module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceRandomClockPastTest
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                          
                                                                          
                                                   
private theorem generic_common_clock_noise_L2_pair_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (s t : ℝ≥0) (hst : s≤t) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let M : ℝ≥0 → Ω → ℝ := fun q ω =>
      I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q);
    (∫ ω : Ω,M s ω*(M t ω-M s ω) ∂μ)=0 := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let M (q : ℝ≥0) (ω : Ω) := I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q)
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hM : Martingale M F μ :=
    generic_stopped_source_common_clock_noise_martingale μ F W hW p v X R I Y S J hX hY
  have hL (q : ℝ≥0) : MemLp (M q) 2 μ :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX θ hθ q).1.sub
      (generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY θ hθ q).1
  have hDi : Integrable (M t-M s) μ := ((hL t).sub (hL s)).integrable (by norm_num)
  have hProd : Integrable (M s*(M t-M s)) μ := (hL s).integrable_mul ((hL t).sub (hL s))
  have hCE : μ[M t-M s|F s]=ᵐ[μ](fun _ : Ω => (0:ℝ)) := by
    have hOwn := condExp_of_stronglyMeasurable (F.le s) (hM.stronglyMeasurable s) (hM.integrable s)
    filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (F s),hM.condExp_ae_eq hst]
      with ω hsub hmart
    rw [hOwn] at hsub
    simpa only [Pi.sub_apply,hmart,sub_self] using hsub
  have hPull := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable s) hProd hDi
  have hz : μ[M s*(M t-M s)|F s]=ᵐ[μ](fun _ : Ω => (0:ℝ)) := by
    filter_upwards [hPull,hCE] with ω hω hzero
    simpa only [Pi.mul_apply,hzero,mul_zero] using hω
  calc
    _ = ∫ ω : Ω,(μ[M s*(M t-M s)|F s]) ω ∂μ := (integral_condExp (F.le s)).symm
    _ = ∫ _ω : Ω,(0:ℝ) ∂μ := integral_congr_ae hz
    _ = 0 := by simp

private theorem generic_common_clock_noise_square_increment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (s t : ℝ≥0) (hst : s≤t) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let M : ℝ≥0 → Ω → ℝ := fun q ω => I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q);
    (∫ ω : Ω,(M t ω-M s ω)^2 ∂μ)=
      (∫ ω : Ω,(M t ω)^2 ∂μ)-(∫ ω : Ω,(M s ω)^2 ∂μ) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let M (q : ℝ≥0) (ω : Ω) := I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q)
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hL (q : ℝ≥0) : MemLp (M q) 2 μ :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX θ hθ q).1.sub
      (generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY θ hθ q).1
  have hProd : Integrable (fun ω : Ω => M s ω*(M t ω-M s ω)) μ :=
    (hL s).integrable_mul ((hL t).sub (hL s))
  have he (ω : Ω) : (M t ω-M s ω)^2=
      (M t ω)^2-(M s ω)^2-2*(M s ω*(M t ω-M s ω)) := by ring
  have hSqDiff : Integrable (fun ω : Ω => (M t ω)^2-(M s ω)^2) μ :=
    (hL t).integrable_sq.sub (hL s).integrable_sq
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub hSqDiff (hProd.const_mul 2),
    integral_sub (hL t).integrable_sq (hL s).integrable_sq,integral_const_mul]
  have hz := generic_common_clock_noise_L2_pair_zero μ F W hW p v X R I Y S J hX hY s t hst
  rw [hz,mul_zero,sub_zero]

private theorem generic_common_clock_physical_difference_noise_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (s t : ℝ≥0) (hst : s≤t) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let M : ℝ≥0 → Ω → ℝ := fun q ω => I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q);
    (∫ ω : Ω,(X ω (boundedClock (θ ω) s)-Y ω (boundedClock (θ ω) s))*
      (M t ω-M s ω) ∂μ)=0 := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let A (ω : Ω) := X ω (boundedClock (θ ω) s)-Y ω (boundedClock (θ ω) s)
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hAN : Measurable[F s] A :=
    ((generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ s).1).sub
      ((generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ s).1)
  have hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤1 := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    have hx' := hx (boundedClock (θ ω) s)
    have hy' := hy (boundedClock (θ ω) s)
    apply abs_le.mpr
    constructor <;> dsimp only [A] <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  have hPX := generic_stopped_solution_random_clock_integral_past_test μ F W hW p v X R I hX
    θ hθ s t hst A hAN 1 (by norm_num) hAB
  have hPY := generic_stopped_solution_random_clock_integral_past_test μ F W hW p v Y S J hY
    θ hθ s t hst A hAN 1 (by norm_num) hAB
  calc
    _ = ∫ ω : Ω,A ω*(I ω (boundedClock (θ ω) t)-I ω (boundedClock (θ ω) s))-
        A ω*(J ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) s)) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => by dsimp only [A];ring)
    _ = (∫ ω : Ω,A ω*(I ω (boundedClock (θ ω) t)-I ω (boundedClock (θ ω) s)) ∂μ)-
        (∫ ω : Ω,A ω*(J ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) s)) ∂μ) :=
      integral_sub hPX.1 hPY.1
    _ = 0 := by rw [hPX.2,hPY.2];ring

private theorem generic_stopped_source_noise_initial_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I) :
    ∀ᵐ ω : Ω ∂μ,I ω 0=0 := by
  filter_upwards [hX.equation,hX.initial,hX.regulatorInitial] with ω he hi hr
  have h := he 0
  simp [boundedClock] at h
  linarith [hi,hr]

private theorem generic_common_clock_noise_grid_square_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J)
    (T : ℝ≥0) (N : ℕ) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ht0 : t 0=0) (htN : t N=T) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let M : ℝ≥0 → Ω → ℝ := fun q ω => I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q);
    (∫ ω : Ω,(∑ j∈Finset.range N,(M (t (j+1)) ω-M (t j) ω)^2) ∂μ)=
      ∫ ω : Ω,(M T ω)^2 ∂μ := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let M (q : ℝ≥0) (ω : Ω) := I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q)
  let e (q : ℝ≥0) := ∫ ω : Ω,(M q ω)^2 ∂μ
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hL (q : ℝ≥0) : MemLp (M q) 2 μ :=
    (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hX θ hθ q).1.sub
      (generic_stopped_source_random_clock_L2_mean μ F W hW p v Y S J hY θ hθ q).1
  have hZero : e 0=0 := by
    have hz : (fun ω : Ω => (M 0 ω)^2)=ᵐ[μ](fun _ : Ω => (0:ℝ)) := by
      filter_upwards [generic_stopped_source_noise_initial_zero μ F p v W X R I hX,
        generic_stopped_source_noise_initial_zero μ F p v W Y S J hY] with ω hx hy
      simp [M,boundedClock,hx,hy]
    exact (integral_congr_ae hz).trans (by simp)
  have hCell (j : ℕ) : (∫ ω : Ω,(M (t (j+1)) ω-M (t j) ω)^2 ∂μ)=e (t (j+1))-e (t j) :=
    generic_common_clock_noise_square_increment μ F W hW p v X R I Y S J hX hY
      (t j) (t (j+1)) (ht (Nat.le_succ j))
  have htel (m : ℕ) : (∑ j∈Finset.range m,(e (t (j+1))-e (t j)))=e (t m)-e (t 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih];ring
  calc
    _ = ∑ j∈Finset.range N,(∫ ω : Ω,(M (t (j+1)) ω-M (t j) ω)^2 ∂μ) :=
      integral_finsetSum _ (fun j _ => ((hL (t (j+1))).sub (hL (t j))).integrable_sq)
    _ = ∑ j∈Finset.range N,(e (t (j+1))-e (t j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hCell j
    _ = e (t N)-e (t 0) := htel N
    _ = e T := by rw [htN,ht0,hZero,sub_zero]

private theorem generic_common_clock_noise_dyadic_square_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) (n : ℕ) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let M : ℝ≥0 → Ω → ℝ := fun q ω => I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q);
    (∫ ω : Ω,(∑ k : Fin (2^n),
      (M ((dyadicLeft T n k).val+dyadicStepWidth T n) ω-M (dyadicLeft T n k).val ω)^2) ∂μ)=
      ∫ ω : Ω,(M T ω)^2 ∂μ := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let M (q : ℝ≥0) (ω : Ω) := I ω (boundedClock (θ ω) q)-J ω (boundedClock (θ ω) q)
  let t (j : ℕ) : ℝ≥0 := (j:ℝ≥0)*dyadicStepWidth T n
  have ht : Monotone t := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) zero_le
  have hGrid := generic_common_clock_noise_grid_square_sum μ F W hW p v X R I Y S J hX hY
    T (2^n) t ht (by simp [t]) (actual_dyadic_clock_total T n)
  have hsum (ω : Ω) : (∑ k : Fin (2^n),
      (M ((dyadicLeft T n k).val+dyadicStepWidth T n) ω-M (dyadicLeft T n k).val ω)^2)=
      ∑ j∈Finset.range (2^n),(M (t (j+1)) ω-M (t j) ω)^2 := by
    have he (j : ℕ) : t (j+1)=t j+dyadicStepWidth T n := by dsimp only [t];push_cast;ring
    simp_rw [he]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (M (t j+dyadicStepWidth T n) ω-M (t j) ω)^2) (2^n)
  rw [integral_congr_ae (Filter.Eventually.of_forall hsum)]
  exact hGrid

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
