module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContactDomination
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperClockRegulatorL2
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                                
                                                                               
                                                                                 
private theorem source_reflection_difference_sum_abs_le_bound
    (X Y R S : ContinuousPath) (B : ℝ) (hB : 0≤B) (hD : ∀ t,|X t-Y t|≤B)
    (hR0 : R 0=0) (hS0 : S 0=0) (hR : Monotone R) (hS : Monotone S)
    (T : ℝ≥0) (n : ℕ) :
    |sourceReflectionDifferenceSum X Y R S T n|≤B*(R T+S T) := by
  have hcell (i : Fin (2^n)) :
      |(X (dyadicLeft T n i).val-Y (dyadicLeft T n i).val)*
        ((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)-
          (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val))|≤
      B*((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)+
        (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val)) := by
    let s := (dyadicLeft T n i).val
    let t := s+dyadicStepWidth T n
    have hst : s≤t := le_add_of_nonneg_right zero_le
    have hRa : 0≤R t-R s := sub_nonneg.mpr (hR hst)
    have hSa : 0≤S t-S s := sub_nonneg.mpr (hS hst)
    change |(X s-Y s)*((R t-R s)-(S t-S s))|≤B*((R t-R s)+(S t-S s))
    rw [abs_mul]
    calc
      _ ≤ B*|(R t-R s)-(S t-S s)| := mul_le_mul_of_nonneg_right (hD s) (abs_nonneg _)
      _ ≤ B*(|R t-R s|+|S t-S s|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hB
      _ = B*((R t-R s)+(S t-S s)) := by rw [abs_of_nonneg hRa,abs_of_nonneg hSa]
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
    _ ≤ ∑ i : Fin (2^n),B*((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)+
        (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val)) :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = B*(R T+S T) := by rw [← Finset.mul_sum,Finset.sum_add_distrib,htelR,htelS]

private theorem unstopped_source_clock_reflection_difference_sign
    {Ω : Type*} [MeasurableSpace Ω] (p : CurieWeiss.Physical.Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hA : IsUnstoppedSourceSolution p v μ F W X R I)
    (hB : IsUnstoppedSourceSolution p v μ F W Y S J)
    (theta : Ω → ℝ≥0∞) (T : ℝ≥0) :
    ∀ᵐ ω : Ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      sourceReflectionDifferenceSum
        (sourceCommonClockPath (X ω) (theta ω))
        (sourceCommonClockPath (Y ω) (theta ω))
        (sourceCommonClockPath (R ω) (theta ω))
        (sourceCommonClockPath (S ω) (theta ω)) T n<ε := by
  filter_upwards [hA.lowerBarrier,hB.lowerBarrier,hA.regulatorInitial,hB.regulatorInitial,
    hA.regulatorMonotone,hB.regulatorMonotone,hA.regulatorContact,hB.regulatorContact]
    with ω hX hY hR0 hS0 hR hS hRc hSc
  apply source_reflection_difference_limsup_nonpos
    (sourceCommonClockPath (X ω) (theta ω)) (sourceCommonClockPath (Y ω) (theta ω))
    (sourceCommonClockPath (R ω) (theta ω)) (sourceCommonClockPath (S ω) (theta ω))
    (source_common_clock_lower (X ω) (theta ω) hX)
    (source_common_clock_lower (Y ω) (theta ω) hY)
    (source_common_clock_initial (R ω) (theta ω) hR0)
    (source_common_clock_initial (S ω) (theta ω) hS0)
    (source_common_clock_monotone (R ω) (theta ω) hR)
    (source_common_clock_monotone (S ω) (theta ω) hS)
  · intro s t hst hfree
    exact (source_common_clock_contact (X ω) (R ω) (theta ω) hRc s t hst hfree).symm
  · intro s t hst hfree
    exact (source_common_clock_contact (Y ω) (S ω) (theta ω) hSc s t hst hfree).symm

private theorem unstopped_upper_contact_integrable_domination
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    Integrable (fun ω => ((m:ℝ)+2)*
      (R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T))) μ ∧
    (∀ᵐ ω : Ω ∂μ,∀ n : ℕ,
      |sourceReflectionDifferenceSum
        (sourceCommonClockPath (X ω) (θ ω)) (sourceCommonClockPath (Y ω) (θ ω))
        (sourceCommonClockPath (R ω) (θ ω)) (sourceCommonClockPath (S ω) (θ ω)) T n|≤
        ((m:ℝ)+2)*(R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T))) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  obtain ⟨C,hC,hCB,hR,hS,hEnv⟩ :=
    unstopped_source_upper_clock_regulator_pair_L2 μ F W hW p v X R I Y S J hX hY m T
  refine ⟨((hR.add hS).integrable (by norm_num)).const_mul ((m:ℝ)+2),?_⟩
  filter_upwards [unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m,
    hX.regulatorInitial,hY.regulatorInitial,hX.regulatorMonotone,hY.regulatorMonotone]
    with ω hD hr0 hs0 hr hs
  intro n
  exact source_reflection_difference_sum_abs_le_bound
    (sourceCommonClockPath (X ω) (θ ω)) (sourceCommonClockPath (Y ω) (θ ω))
    (sourceCommonClockPath (R ω) (θ ω)) (sourceCommonClockPath (S ω) (θ ω))
    ((m:ℝ)+2) (by positivity) hD
    (source_common_clock_initial (R ω) (θ ω) hr0)
    (source_common_clock_initial (S ω) (θ ω) hs0)
    (source_common_clock_monotone (R ω) (θ ω) hr)
    (source_common_clock_monotone (S ω) (θ ω) hs) T n

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
