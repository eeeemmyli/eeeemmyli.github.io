module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericGridCutoffAdaptation
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                              
                                                                              
                                                              
private theorem generic_raw_grid_cutoff_martingale_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : Icc 0 T → Ω → ℝ) (hHN : ∀ q,Measurable[F q.val] (H q))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ q : Icc 0 T,|H q ω|≤C) :
    let P : ℕ → Ω → ℝ := fun j => genericRawStoppedDyadicSum T n
      (fun η => min (τ η) (((j:ℝ≥0)*dyadicStepWidth T n : ℝ≥0):ℝ≥0∞)) H W;
    Martingale P (genericGridFiltration F (dyadicStepWidth T n)) μ ∧ ∀ j,MemLp (P j) 2 μ := by
  dsimp only
  let u : ℝ≥0 := dyadicStepWidth T n
  let t (j : ℕ) : ℝ≥0 := (j:ℝ≥0)*u
  let P (j : ℕ) := genericRawStoppedDyadicSum T n (fun η => min (τ η) (t j:ℝ≥0∞)) H W
  have hHL2 (q : Icc 0 T) : MemLp (H q) 2 μ := by
    apply MemLp.of_bound ((hHN q).mono (F.le q.val) le_rfl).aestronglyMeasurable C
    filter_upwards [hB] with ω hω
    simpa only [Real.norm_eq_abs] using hω q
  have hPL2 (j : ℕ) : MemLp (P j) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n _ (hτ.min_const (t j)) H hHN hHL2).1
  have hPN (j : ℕ) : Measurable[F (t j)] (P j) :=
    generic_raw_grid_cutoff_measurable F W hW.adapted T n j τ hτ H hHN
  refine ⟨⟨fun j => (hPN j).stronglyMeasurable,?_⟩,hPL2⟩
  intro i j hij
  have htime : t i≤t j := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hmin (ω : Ω) : min (min (τ ω) (t j:ℝ≥0∞)) (t i:ℝ≥0∞)=min (τ ω) (t i:ℝ≥0∞) := by
    rw [min_assoc,min_eq_right (by exact_mod_cast htime : (t i:ℝ≥0∞)≤(t j:ℝ≥0∞))]
  have hSets : ∀ U : Set Ω,MeasurableSet[F (t i)] U → μ U<∞ →
      (∫ ω in U,P i ω ∂μ)=(∫ ω in U,P j ω ∂μ) := by
    intro U hU hFin
    let A : Ω → ℝ := U.indicator (fun _ => (1:ℝ))
    have hAN : Measurable[F (t i)] A := measurable_const.indicator hU
    have hAB : ∀ᵐ ω : Ω ∂μ,|A ω|≤1 := by
      apply Filter.Eventually.of_forall
      intro ω
      by_cases hω : ω∈U <;> simp [A,hω]
    have hPast := generic_raw_stopped_finite_past_test μ F W hW T (t i) n
      (fun η => min (τ η) (t j:ℝ≥0∞)) (hτ.min_const (t j)) H hHN C hC hB A hAN 1 (by norm_num) hAB
    simp only [hmin] at hPast
    have hEq : (fun ω : Ω => A ω*(P j ω-P i ω))=U.indicator (fun ω => P j ω-P i ω) := by
      funext ω
      by_cases hω : ω∈U <;> simp [A,hω]
    change (∫ ω : Ω,A ω*(P j ω-P i ω) ∂μ)=0 at hPast
    rw [hEq,integral_indicator ((F.le (t i)) U hU),
      integral_sub ((hPL2 j).integrable (by norm_num)).integrableOn ((hPL2 i).integrable (by norm_num)).integrableOn] at hPast
    linarith
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le (t i)) ((hPL2 j).integrable (by norm_num))
    (fun U hU hFin => ((hPL2 i).integrable (by norm_num)).integrableOn) hSets
    (hPN i).stronglyMeasurable.aestronglyMeasurable).symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
