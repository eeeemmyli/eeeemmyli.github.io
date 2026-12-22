module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceCommonClockDifference
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedSquareTimeRiemann
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                              
                                                                         
                                                                             
private theorem generic_stopped_source_common_clock_isometry
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial)
    (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    (∫ ω : Ω,(I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T))^2 ∂μ)=
      ∫ ω : Ω,(∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
        (extendedSigma p (X ω (Real.toNNReal r))-
          extendedSigma p (Y ω (Real.toNNReal r)))^2) ∂μ := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let H (q : ℝ≥0) (ω : Ω) : ℝ := extendedSigma p (X ω q)-extendedSigma p (Y ω q)
  let D (ω : Ω) : ℝ := I ω (boundedClock (θ ω) T)-J ω (boundedClock (θ ω) T)
  obtain ⟨hθ,hHN,hc,C,hC,hB⟩ :=
    generic_stopped_source_common_clock_integrand_data μ F W p v X R I Y S J hX hY
  have hBound : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤2*C :=
    Filter.Eventually.of_forall hB
  have hHL2 (q : Icc 0 T) : MemLp (H q.val) 2 μ := by
    apply MemLp.of_bound ((hHN q.val).mono (F.le q.val) le_rfl).aestronglyMeasurable (2*C)
    filter_upwards [hBound] with ω hω
    simpa only [Real.norm_eq_abs] using hω q.val
  let raw (n : ℕ) := genericRawStoppedDyadicSum T n θ (fun q η => H q.val η) W
  have hRaw (n : ℕ) : MemLp (raw n) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n θ hθ
      (fun q η => H q.val η) (fun q => hHN q.val) hHL2).1
  have hSource := generic_stopped_source_common_clock_difference_L2 μ F W hW p v
    X R I Y S J hX hY T
  have hD : MemLp D 2 μ := hSource.1
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hRaw n).toLp (raw n)
  let Z : Lp ℝ 2 μ := hD.toLp D
  have he (n : ℕ) : eLpNorm (fun ω : Ω => Sn n ω-D ω) 2 μ=
      eLpNorm (fun ω : Ω => raw n ω-D ω) 2 μ :=
    eLpNorm_congr_ae ((hRaw n).coeFn_toLp.sub Filter.EventuallyEq.rfl)
  have hL : Tendsto Sn atTop (𝓝 Z) :=
    Lp.tendsto_Lp_of_tendsto_eLpNorm D hD (by
      change Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω => Sn n ω-D ω) 2 μ)
        atTop (𝓝 (0:ℝ≥0∞))
      simpa only [he] using hSource.2)
  have hSq (A : Lp ℝ 2 μ) : ‖A‖^2=∫ ω : Ω,(A ω)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ω => by
      change inner ℝ (A ω) (A ω) = (A ω)^2
      rw [Real.inner_apply]
      ring)
  have hSnSq (n : ℕ) : ‖Sn n‖^2=∫ ω : Ω,(raw n ω)^2 ∂μ := by
    rw [hSq]
    apply integral_congr_ae
    filter_upwards [(hRaw n).coeFn_toLp] with ω hω
    rw [hω]
  have hZSq : ‖Z‖^2=∫ ω : Ω,(D ω)^2 ∂μ := by
    rw [hSq]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp] with ω hω
    rw [hω]
  have hSecond : Tendsto (fun n => ∫ ω : Ω,(raw n ω)^2 ∂μ) atTop
      (𝓝 (∫ ω : Ω,(D ω)^2 ∂μ)) := by
    have h := ((continuous_norm : Continuous (fun A : Lp ℝ 2 μ => ‖A‖)).pow 2).continuousAt.tendsto.comp hL
    change Tendsto (fun n => ‖Sn n‖^2) atTop (𝓝 (‖Z‖^2)) at h
    simpa only [hSnSq,hZSq] using h
  have hTime := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ H hHN hc
    (2*C) (by positivity) hBound).2
  have hFinite (n : ℕ) : (∫ ω : Ω,(raw n ω)^2 ∂μ)=
      ∫ ω : Ω,genericStoppedSquareTimeSum T n θ H ω ∂μ :=
    generic_raw_stopped_square_time_isometry μ F W hW T n θ hθ H hHN hHL2
  have hSecond' : Tendsto (fun n => ∫ ω : Ω,genericStoppedSquareTimeSum T n θ H ω ∂μ)
      atTop (𝓝 (∫ ω : Ω,(D ω)^2 ∂μ)) := by
    simpa only [hFinite] using hSecond
  exact tendsto_nhds_unique hSecond' hTime

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
