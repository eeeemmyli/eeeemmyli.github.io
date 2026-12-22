module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockRegulatorL2
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                         
                                                                             
private theorem source_reflection_difference_sum_abs_le
    (X Y R S : ContinuousPath) (hD : ∀ t,|X t-Y t|≤1)
    (hR0 : R 0=0) (hS0 : S 0=0) (hR : Monotone R) (hS : Monotone S)
    (T : ℝ≥0) (n : ℕ) :
    |sourceReflectionDifferenceSum X Y R S T n|≤R T+S T := by
  have hcell (i : Fin (2^n)) :
      |(X (dyadicLeft T n i).val-Y (dyadicLeft T n i).val)*
        ((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)-
          (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val))|≤
      (R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)+
        (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val) := by
    let s := (dyadicLeft T n i).val
    let t := s+dyadicStepWidth T n
    have hst : s≤t := le_add_of_nonneg_right zero_le
    have hRa : 0≤R t-R s := sub_nonneg.mpr (hR hst)
    have hSa : 0≤S t-S s := sub_nonneg.mpr (hS hst)
    change |(X s-Y s)*((R t-R s)-(S t-S s))|≤(R t-R s)+(S t-S s)
    rw [abs_mul]
    calc
      _ ≤ 1*|(R t-R s)-(S t-S s)| := mul_le_mul_of_nonneg_right (hD s) (abs_nonneg _)
      _ ≤ 1*(|R t-R s|+|S t-S s|) := mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_one
      _ = (R t-R s)+(S t-S s) := by rw [abs_of_nonneg hRa,abs_of_nonneg hSa,one_mul]
  have htelR : (∑ i : Fin (2^n),(R ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      R (dyadicLeft T n i).val))=R T := by rw [actual_dyadic_continuous_increment_sum,hR0,sub_zero]
  have htelS : (∑ i : Fin (2^n),(S ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      S (dyadicLeft T n i).val))=S T := by rw [actual_dyadic_continuous_increment_sum,hS0,sub_zero]
  unfold sourceReflectionDifferenceSum
  calc
    _ ≤ ∑ i : Fin (2^n),|(X (dyadicLeft T n i).val-Y (dyadicLeft T n i).val)*
        ((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)-
          (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2^n),((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)+
        (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val)) :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = R T+S T := by rw [Finset.sum_add_distrib,htelR,htelS]

private theorem stopped_source_common_clock_contact_integrable_domination
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hA : IsStoppedSourceSolution p v μ F W X R I)
    (hB : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    Integrable (fun ω => R ω (boundedClock (theta ω) T)+S ω (boundedClock (theta ω) T)) μ ∧
    (∀ᵐ ω : Ω ∂μ,∀ n : ℕ,
      |sourceReflectionDifferenceSum
        (sourceCommonClockPath (X ω) (theta ω)) (sourceCommonClockPath (Y ω) (theta ω))
        (sourceCommonClockPath (R ω) (theta ω)) (sourceCommonClockPath (S ω) (theta ω)) T n|≤
      R ω (boundedClock (theta ω) T)+S ω (boundedClock (theta ω) T)) := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have htheta : IsStoppingTime F theta :=
    (generic_firstZeroHit_isStoppingTime F X hA.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hB.adaptedX)
  refine ⟨((stopped_source_regulator_random_clock_L2 μ F W hW p v X R I hA theta htheta T).add
    (stopped_source_regulator_random_clock_L2 μ F W hW p v Y S J hB theta htheta T)).integrable (by norm_num),?_⟩
  filter_upwards [hA.physical,hB.physical,hA.regulatorInitial,hB.regulatorInitial,
    hA.regulatorMonotone,hB.regulatorMonotone] with ω hX hY hR0 hS0 hR hS
  intro n
  apply source_reflection_difference_sum_abs_le
    (sourceCommonClockPath (X ω) (theta ω)) (sourceCommonClockPath (Y ω) (theta ω))
    (sourceCommonClockPath (R ω) (theta ω)) (sourceCommonClockPath (S ω) (theta ω))
  · intro t
    apply abs_le.mpr
    have hXt := hX (boundedClock (theta ω) t)
    have hYt := hY (boundedClock (theta ω) t)
    change -1≤X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t) ∧
      X ω (boundedClock (theta ω) t)-Y ω (boundedClock (theta ω) t)≤1
    constructor <;> linarith [hXt.1,hXt.2,hYt.1,hYt.2]
  · exact source_common_clock_initial (R ω) (theta ω) hR0
  · exact source_common_clock_initial (S ω) (theta ω) hS0
  · exact source_common_clock_monotone (R ω) (theta ω) hR
  · exact source_common_clock_monotone (S ω) (theta ω) hS

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
