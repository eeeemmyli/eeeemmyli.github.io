module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedDyadicSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedTimeRiemann
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                          
                                                                            
                                                                      
private def genericStoppedSquareTimeSum
    {Ω : Type*} (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin (2^n),if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then
    (H (dyadicLeft T n k).val ω)^2*(dyadicStepWidth T n:ℝ) else 0

private theorem generic_stopped_square_time_sum_tendsto
    {Ω : Type*} (T : ℝ≥0) (τ : Ω → ℝ≥0∞)
    (H : ℝ≥0 → Ω → ℝ) (hc : ∀ ω,Continuous (fun q => H q ω)) (ω : Ω) :
    Tendsto (fun n => genericStoppedSquareTimeSum T n τ H ω) atTop
      (𝓝 (∫ r in (0:ℝ)..(boundedClock (τ ω) T:ℝ), (H (Real.toNNReal r) ω)^2)) := by
  let P : C(ℝ≥0,ℝ) := ⟨fun q => (H q ω)^2,(hc ω).pow 2⟩
  exact actual_stopped_time_riemann_tendsto P T (τ ω)

private theorem generic_stopped_square_time_sum_bound
    {Ω : Type*} (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞)
    (H : ℝ≥0 → Ω → ℝ) (B : ℝ) (hB : 0≤B) (ω : Ω)
    (hb : ∀ q : ℝ≥0,|H q ω|≤B) :
    0≤genericStoppedSquareTimeSum T n τ H ω ∧
      genericStoppedSquareTimeSum T n τ H ω≤B^2*(T:ℝ) := by
  have htotal : ((2^n:ℕ):ℝ)*(dyadicStepWidth T n:ℝ)=(T:ℝ) := by
    exact_mod_cast actual_dyadic_clock_total T n
  constructor
  · apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  · calc
      _ ≤ ∑ _k : Fin (2^n),B^2*(dyadicStepWidth T n:ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        split_ifs
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hs := mul_self_le_mul_self (abs_nonneg (H (dyadicLeft T n k).val ω))
            (hb (dyadicLeft T n k).val)
          nlinarith [sq_abs (H (dyadicLeft T n k).val ω)]
        · positivity
      _ = B^2*(T:ℝ) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [←htotal]
        ring

private theorem generic_stopped_square_time_integral_expectation_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (T : ℝ≥0) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : ℝ≥0 → Ω → ℝ) (hHN : ∀ q,Measurable[F q] (H q))
    (hc : ∀ ω,Continuous (fun q => H q ω)) (B : ℝ) (hB : 0≤B)
    (hb : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤B) :
    Integrable (fun ω : Ω => ∫ r in (0:ℝ)..(boundedClock (τ ω) T:ℝ),
      (H (Real.toNNReal r) ω)^2) μ ∧
    Tendsto (fun n => ∫ ω : Ω,genericStoppedSquareTimeSum T n τ H ω ∂μ)
      atTop (𝓝 (∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (τ ω) T:ℝ),
        (H (Real.toNNReal r) ω)^2) ∂μ)) := by
  let Q (n : ℕ) := genericStoppedSquareTimeSum T n τ H
  let A (ω : Ω) := ∫ r in (0:ℝ)..(boundedClock (τ ω) T:ℝ),
    (H (Real.toNNReal r) ω)^2
  have hQ (n : ℕ) : Measurable (Q n) := by
    apply Finset.measurable_sum
    intro k _
    exact Measurable.ite ((F.le _) _ (hτ.measurableSet_gt _))
      ((((hHN _).mono (F.le _) le_rfl).pow_const 2).mul_const _) measurable_const
  have hlim : ∀ᵐ ω : Ω ∂μ,Tendsto (fun n => Q n ω) atTop (𝓝 (A ω)) :=
    Filter.Eventually.of_forall (generic_stopped_square_time_sum_tendsto T τ H hc)
  have hbd (n : ℕ) : ∀ᵐ ω : Ω ∂μ,‖Q n ω‖≤B^2*(T:ℝ) := by
    filter_upwards [hb] with ω hω
    have h := generic_stopped_square_time_sum_bound T n τ H B hB ω hω
    simpa only [Q,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hQ n).aestronglyMeasurable) hlim
  have hAb : ∀ᵐ ω : Ω ∂μ,‖A ω‖≤B^2*(T:ℝ) := by
    filter_upwards [hlim,ae_all_iff.2 hbd] with ω hω hbound
    exact le_of_tendsto (hω.norm) (Filter.Eventually.of_forall hbound)
  refine ⟨(integrable_const (B^2*(T:ℝ))).mono' hAm hAb,?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω => B^2*(T:ℝ))
    (fun n => (hQ n).aestronglyMeasurable) (integrable_const _) hbd hlim

private theorem generic_raw_stopped_square_time_isometry
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : ℝ≥0 → Ω → ℝ) (hHN : ∀ q,Measurable[F q] (H q))
    (hHL2 : ∀ q : Icc 0 T,MemLp (H q.val) 2 μ) :
    (∫ ω : Ω,(genericRawStoppedDyadicSum T n τ (fun q η => H q.val η) W ω)^2 ∂μ)=
      ∫ ω : Ω,genericStoppedSquareTimeSum T n τ H ω ∂μ := by
  let G (k : Fin (2^n)) (ω : Ω) : ℝ :=
    if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then H (dyadicLeft T n k).val ω else 0
  have hGL2 (k : Fin (2^n)) : MemLp (G k) 2 μ := by
    have hset : MeasurableSet {ω : Ω | ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω} :=
      (F.le _) _ (hτ.measurableSet_gt _)
    convert (hHL2 (dyadicLeft T n k)).indicator hset.nullMeasurableSet using 1
    funext ω
    simp only [G, Set.indicator_apply, Set.mem_setOf_eq]
  have hEq (ω : Ω) : genericStoppedSquareTimeSum T n τ H ω=
      ∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*(G k ω)^2 := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [G]
    split_ifs <;> ring
  rw [(generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ
    (fun q η => H q.val η) (fun q => hHN q.val) hHL2).2.2]
  rw [integral_congr_ae (Filter.Eventually.of_forall hEq),
    integral_finsetSum _ (fun k _ => (hGL2 k).integrable_sq.const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
