module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFirstZeroHit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFiniteCellIsometry
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.Padding
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps

/-! Genuine finite stopped source-noise sums over arbitrary filtered Brownian
spaces. All coefficient bounds and first-hit stopping facts are produced.
Neither source-solution existence nor a desired expectation is a premise. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion Lamperti StochasticIntegration
noncomputable section

private theorem generic_extendedSigma_continuous (p : Parameters) : Continuous (extendedSigma p) := by
  have hP : Continuous physicalProjection := continuous_const.max (continuous_const.min continuous_id)
  exact Real.continuous_sqrt.comp
    ((continuous_const.mul ((CurieWeiss.continuous_exactAmplitude p.N (beta p)).comp hP)).div_const (p.N:ℝ))

private theorem generic_extendedSigma_uniform_bound (p : Parameters) :
    ∃ C : ℝ,0<C ∧ ∀ x : ℝ,|extendedSigma p x|≤C := by
  have hP (x : ℝ) : physicalProjection x∈Icc (-1:ℝ) 0 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨y,hy,hmax⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 0)).exists_isMaxOn
    ⟨0,by norm_num⟩ (raw_noise_continuous p).abs.continuousOn
  refine ⟨|Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ))|+1,by positivity,?_⟩
  intro x
  exact (hmax (hP x)).trans (by linarith)

private theorem generic_stopped_source_noise_sum_L2_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (X : Ω → ContinuousPath)
    (hXN : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)) (T : ℝ≥0) (n : ℕ) :
    MemLp (stoppedNoiseSum p X W T n) 2 μ ∧
      (∫ ω : Ω,stoppedNoiseSum p X W T n ω ∂μ)=0 := by
  obtain ⟨C,hC,hB⟩ := generic_extendedSigma_uniform_bound p
  have hτ := generic_firstZeroHit_isStoppingTime F X hXN
  let G (k : Fin (2^n)) (ω : Ω) : ℝ :=
    if ((dyadicLeft T n k).val:ℝ≥0∞)<firstZeroHit (X ω)
    then extendedSigma p (X ω (dyadicLeft T n k).val) else 0
  have hGN (k : Fin (2^n)) : Measurable[F (dyadicLeft T n k).val] (G k) :=
    Measurable.ite (hτ.measurableSet_gt (dyadicLeft T n k).val)
      ((generic_extendedSigma_continuous p).measurable.comp (hXN _)) measurable_const
  have hGL2 (k : Fin (2^n)) : MemLp (G k) 2 μ := by
    apply MemLp.of_bound ((hGN k).mono (F.le _) le_rfl).aestronglyMeasurable C
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs]
    dsimp only [G]
    split_ifs
    · exact hB _
    · simpa only [abs_zero] using hC.le
  have hMom := generic_filtered_finite_cells_isometry μ F W hW
    (fun k : Fin (2^n) => (dyadicLeft T n k).val) (fun _ => dyadicStepWidth T n)
    (actual_dyadic_grid_order T n) G hGN hGL2
  have hEq : stoppedNoiseSum p X W T n=(fun ω : Ω => ∑ k : Fin (2^n),G k ω*
      (W ω ((dyadicLeft T n k).val+dyadicStepWidth T n)-W ω (dyadicLeft T n k).val)) := by
    funext ω
    unfold stoppedNoiseSum
    apply Finset.sum_congr rfl
    intro k _
    change (if ((dyadicLeft T n k).val:ℝ≥0∞)<firstZeroHit (X ω) then
      extendedSigma p (X ω (dyadicLeft T n k).val)*
        (W ω ((dyadicLeft T n k).val+dyadicStepWidth T n)-W ω (dyadicLeft T n k).val) else 0)=_
    dsimp only [G]
    split_ifs <;> first | rfl | simp only [zero_mul]
  rw [hEq]
  exact ⟨hMom.1,hMom.2.1⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
