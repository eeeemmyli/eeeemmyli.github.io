module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFiniteCellIsometry
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps
import Mathlib.Probability.Process.Stopping

/-! Literal generic raw stopped Brownian sums. Adaptation is to the WHOLE
supplied filtration. No past-factor choice or new model interface is used. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

private def genericRawStoppedDyadicSum
    {Ω : Type*} (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞)
    (H : Icc 0 T → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) : ℝ :=
  ∑ k : Fin (2^n),(if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then H (dyadicLeft T n k) ω else 0)*
    (W ω ((dyadicLeft T n k).val+dyadicStepWidth T n)-W ω (dyadicLeft T n k).val)

private theorem generic_raw_stopped_dyadic_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : Icc 0 T → Ω → ℝ) (hHN : ∀ t,Measurable[F t.val] (H t))
    (hHL2 : ∀ t,MemLp (H t) 2 μ) :
    MemLp (genericRawStoppedDyadicSum T n τ H W) 2 μ ∧
      (∫ ω : Ω,genericRawStoppedDyadicSum T n τ H W ω ∂μ)=0 ∧
      (∫ ω : Ω,(genericRawStoppedDyadicSum T n τ H W ω)^2 ∂μ)=
        ∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*
          (∫ ω : Ω,(if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then H (dyadicLeft T n k) ω else 0)^2 ∂μ) := by
  let G (k : Fin (2^n)) (ω : Ω) : ℝ :=
    if ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω then H (dyadicLeft T n k) ω else 0
  have hGN (k : Fin (2^n)) : Measurable[F (dyadicLeft T n k).val] (G k) :=
    Measurable.ite (hτ.measurableSet_gt _) (hHN _) measurable_const
  have hGL2 (k : Fin (2^n)) : MemLp (G k) 2 μ := by
    have hset : MeasurableSet {ω : Ω | ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω} :=
      (F.le _) _ (hτ.measurableSet_gt _)
    have hI := (hHL2 (dyadicLeft T n k)).indicator hset.nullMeasurableSet
    have he : ({ω : Ω | ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω}.indicator (H (dyadicLeft T n k)))=G k := by
      funext ω
      by_cases hlt : ((dyadicLeft T n k).val:ℝ≥0∞)<τ ω
      · simp [Set.indicator,G,hlt]
      · simp [Set.indicator,G,hlt]
    rw [he] at hI
    exact hI
  exact generic_filtered_finite_cells_isometry μ F W hW
    (fun k : Fin (2^n) => (dyadicLeft T n k).val) (fun _ => dyadicStepWidth T n)
    (actual_dyadic_grid_order T n) G hGN hGL2

private theorem generic_raw_stopped_source_sum_eq
    {Ω : Type*} (p : CurieWeiss.Physical.Parameters) (X W : Ω → ContinuousPath)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    genericRawStoppedDyadicSum T n (fun η => firstZeroHit (X η))
      (fun t η => extendedSigma p (X η t.val)) W ω=stoppedNoiseSum p X W T n ω := by
  unfold genericRawStoppedDyadicSum stoppedNoiseSum
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [ite_mul,zero_mul]
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
