module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedDyadicSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceNoiseMoments
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                          
                                                                           
                                                                         
private theorem generic_raw_unstopped_source_sum_eq
    {Ω : Type*} (p : Parameters) (X W : Ω → ContinuousPath)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    genericRawStoppedDyadicSum T n (fun _ : Ω => (∞:ℝ≥0∞))
      (fun q η => extendedSigma p (X η q.val)) W ω=unstoppedNoiseSum p X W T n ω := by
  unfold genericRawStoppedDyadicSum unstoppedNoiseSum
  apply Finset.sum_congr rfl
  intro k _
  simp only [ENNReal.coe_lt_top,if_true,dyadicLeft,dyadicStepWidth]

private theorem generic_infinite_clock_isStoppingTime
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) :
    IsStoppingTime F (fun _ : Ω => (∞:ℝ≥0∞)) := by
  intro t
  change MeasurableSet[F t] {ω : Ω | (∞:ℝ≥0∞)≤(t:ℝ≥0∞)}
  have hset : {ω : Ω | (∞:ℝ≥0∞)≤(t:ℝ≥0∞)}=∅ := by
    ext ω
    exact iff_false_intro (not_le_of_gt ENNReal.coe_lt_top)
  rw [hset]
  exact @MeasurableSet.empty Ω (F t)

private theorem generic_unstopped_raw_infinity_noise_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (X : Ω → ContinuousPath)
    (hXN : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)) (T : ℝ≥0) (n : ℕ) :
    MemLp (unstoppedNoiseSum p X W T n) 2 μ ∧
    (∫ ω : Ω,unstoppedNoiseSum p X W T n ω ∂μ)=0 ∧
    (∫ ω : Ω,(unstoppedNoiseSum p X W T n ω)^2 ∂μ)=
      ∑ k : Fin (2^n),(dyadicStepWidth T n:ℝ)*
        (∫ ω : Ω,(extendedSigma p (X ω (dyadicLeft T n k).val))^2 ∂μ) := by
  have hinf := generic_infinite_clock_isStoppingTime F
  obtain ⟨C,hC,hCB⟩ := generic_extendedSigma_uniform_bound p
  have hHN (q : Icc 0 T) : Measurable[F q.val] (fun ω => extendedSigma p (X ω q.val)) :=
    (generic_extendedSigma_continuous p).measurable.comp (hXN q.val)
  have hHL2 (q : Icc 0 T) : MemLp (fun ω => extendedSigma p (X ω q.val)) 2 μ :=
    MemLp.of_bound ((hHN q).mono (F.le q.val) le_rfl).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hCB (X ω q.val)))
  have hm := generic_raw_stopped_dyadic_moments μ F W hW T n
    (fun _ : Ω => (∞:ℝ≥0∞)) hinf (fun q η => extendedSigma p (X η q.val)) hHN hHL2
  have hfun : genericRawStoppedDyadicSum T n (fun _ : Ω => (∞:ℝ≥0∞))
      (fun q η => extendedSigma p (X η q.val)) W=unstoppedNoiseSum p X W T n :=
    funext (generic_raw_unstopped_source_sum_eq p X W T n)
  rw [hfun] at hm
  simpa only [ENNReal.coe_lt_top,if_true] using hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
