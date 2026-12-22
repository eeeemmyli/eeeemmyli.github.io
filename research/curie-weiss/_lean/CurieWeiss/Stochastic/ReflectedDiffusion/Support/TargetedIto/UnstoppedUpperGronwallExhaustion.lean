module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperEnergyLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockMeanSquareUniqueness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockEnergyCoefficients
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperSquareAnalysis
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Bases
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                           
                                                                         
                                                                             
private theorem unstopped_upper_clock_integral_gronwall_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    let e : ℝ≥0 → ℝ := fun t => ∫ ω : Ω,
      (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2 ∂μ;
    ∃ K : ℝ,0≤K ∧ ∀ T : ℝ≥0,e T≤K*(∫ r in (0:ℝ)..(T:ℝ),e (Real.toNNReal r)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  obtain ⟨Lb,Ls,hb,hs,hCoeff⟩ := generic_source_extended_energy_bound p
  let K : ℝ := 2*(Lb:ℝ)+(Ls:ℝ)^2
  have hK : 0≤K := by dsimp only [K];positivity
  refine ⟨K,hK,fun T => ?_⟩
  let D (ω : Ω) := ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
    (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2
  let B (ω : Ω) := ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
    (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2
  let A (ω : Ω) := ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
    (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
      (extendedDrift p (X ω (Real.toNNReal r))-
       extendedDrift p (Y ω (Real.toNNReal r)))
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  have hAint : Integrable A μ :=
    (unstopped_source_upper_clock_drift_energy_expectation_limit μ F W hW p v X R I Y S J hX hY m T).2.1
  obtain ⟨hHN,hc,C,hC,hCB⟩ :=
    generic_unstopped_source_pair_integrand_data μ F W p v X R I Y S J hX hY
  have hBint : Integrable B μ := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ
    (fun q ω => extendedSigma p (X ω q)-extendedSigma p (Y ω q)) hHN hc (2*C) (by positivity)
    (Filter.Eventually.of_forall hCB)).1
  let H (q : ℝ≥0) (ω : Ω) := X ω (boundedClock (θ ω) q)-Y ω (boundedClock (θ ω) q)
  have hZn (q : ℝ≥0) : Measurable[F q] (H q) :=
    ((generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ q).1).sub
      ((generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ q).1)
  have hZc (ω : Ω) : Continuous (fun q : ℝ≥0 => H q ω) := by
    exact (sourceCommonClockPath (X ω) (θ ω)).continuous.sub
      (sourceCommonClockPath (Y ω) (θ ω)).continuous
  have hZB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤(m:ℝ)+2 :=
    unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m
  have hDint0 := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ
    H hZn hZc ((m:ℝ)+2) (by positivity) hZB).1
  have hDId (ω : Ω) :
      (∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),(H (Real.toNNReal r) ω)^2)=D ω := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (boundedClock (θ ω) T).coe_nonneg] at hr
    dsimp only [H]
    rw [bounded_source_clock_identity_before_horizon (θ ω) T r hr]
  have hDint : Integrable D μ := by simpa only [hDId] using hDint0
  have hPoint : ∀ᵐ ω : Ω ∂μ,2*A ω+B ω≤K*D ω := by
    apply Filter.Eventually.of_forall
    intro ω
    let q := boundedClock (θ ω) T
    have cX : Continuous (fun r : ℝ => X ω (Real.toNNReal r)) :=
      (X ω).continuous.comp continuous_real_toNNReal
    have cY : Continuous (fun r : ℝ => Y ω (Real.toNNReal r)) :=
      (Y ω).continuous.comp continuous_real_toNNReal
    have hDriftContinuous : Continuous (extendedDrift p) := by
      obtain ⟨Lb,hLb⟩ := generic_source_drift_global_lipschitz p
      exact hLb.continuous
    have cDrift : Continuous (fun r : ℝ =>
        (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
        (extendedDrift p (X ω (Real.toNNReal r))-
         extendedDrift p (Y ω (Real.toNNReal r)))) :=
      (cX.sub cY).mul ((hDriftContinuous.comp cX).sub
        (hDriftContinuous.comp cY))
    have cSigma : Continuous (fun r : ℝ =>
        (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2) :=
      (((generic_extendedSigma_continuous p).comp cX).sub
        ((generic_extendedSigma_continuous p).comp cY)).pow 2
    have hLeft : IntervalIntegrable (fun r : ℝ =>
        2*((X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
          (extendedDrift p (X ω (Real.toNNReal r))-
            extendedDrift p (Y ω (Real.toNNReal r))))+
        (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2)
        volume 0 (q:ℝ) :=
      ((cDrift.const_mul 2).add cSigma).intervalIntegrable (μ := volume) 0 (q:ℝ)
    have hRight : IntervalIntegrable (fun r : ℝ =>
        K*(X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2) volume 0 (q:ℝ) :=
      (((cX.sub cY).pow 2).const_mul K).intervalIntegrable (μ := volume) 0 (q:ℝ)
    have hMono := intervalIntegral.integral_mono_on q.coe_nonneg hLeft hRight (fun r _ => by
      have h := hCoeff (X ω (Real.toNNReal r)) (Y ω (Real.toNNReal r))
      dsimp only [K]
      nlinarith [h])
    rw [intervalIntegral.integral_add ((cDrift.const_mul 2).intervalIntegrable (μ := volume) 0 (q:ℝ))
        (cSigma.intervalIntegrable (μ := volume) 0 (q:ℝ)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hMono
    exact hMono
  have hOuter : (∫ ω : Ω,2*A ω+B ω ∂μ)≤∫ ω : Ω,K*D ω ∂μ :=
    integral_mono_ae ((hAint.const_mul 2).add hBint) (hDint.const_mul K) hPoint
  rw [integral_add (hAint.const_mul 2) hBint,integral_const_mul,integral_const_mul] at hOuter
  have hEnergy := unstopped_upper_clock_energy_inequality μ F W hW p v X R I Y S J hX hY m T
  have hExchange := unstopped_upper_clock_square_integral_exchange_le μ F W hW p v X R I Y S J hX hY m T
  exact hEnergy.trans (hOuter.trans (mul_le_mul_of_nonneg_left hExchange hK))

private theorem unstopped_upper_clock_mean_square_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) :
    ∀ T : ℝ≥0,(∫ ω : Ω,
      (X ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) T)-
       Y ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) T))^2 ∂μ)=0 := by
  obtain ⟨hc,h0,hn⟩ := unstopped_upper_clock_square_expectation_regularity μ F p v
    W X R I Y S J hX hY m
  obtain ⟨K,hK,hBound⟩ := unstopped_upper_clock_integral_gronwall_bound μ F W hW p v
    X R I Y S J hX hY m
  exact continuous_nonneg_integral_gronwall_zero _ hc (fun t => (hn t).1) K hK hBound

private theorem unstopped_upper_clock_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) :
    ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
      X ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) t)=
      Y ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) t) := by
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  have hEach (t : ℝ≥0) : ∀ᵐ ω : Ω ∂μ,
      X ω (boundedClock (θ ω) t)=Y ω (boundedClock (θ ω) t) := by
    have hMeas : AEStronglyMeasurable (fun ω : Ω =>
        (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2) μ := by
      have hx := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t).1
      have hy := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t).1
      exact (((hx.sub hy).pow_const 2).mono (F.le t) le_rfl).aestronglyMeasurable
    have hBound : ∀ᵐ ω : Ω ∂μ,‖(X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2‖≤((m:ℝ)+2)^2 := by
      filter_upwards [unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m]
        with ω hω
      have hd := hω t
      have hs := mul_self_le_mul_self (abs_nonneg _) hd
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))]
    have hInt := (integrable_const (((m:ℝ)+2)^2)).mono' hMeas hBound
    have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hInt).1
      (unstopped_upper_clock_mean_square_zero μ F W hW p v X R I Y S J hX hY m t)
    filter_upwards [hz] with ω hω
    change (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2=0 at hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hCount : ∀ᵐ ω : Ω ∂μ,∀ n : ℕ,
      X ω (boundedClock (θ ω) (TopologicalSpace.denseSeq ℝ≥0 n))=
      Y ω (boundedClock (θ ω) (TopologicalSpace.denseSeq ℝ≥0 n)) :=
    ae_all_iff.2 (fun n => hEach (TopologicalSpace.denseSeq ℝ≥0 n))
  filter_upwards [hCount] with ω hω
  have he : (fun t : ℝ≥0 => sourceCommonClockPath (X ω) (θ ω) t)=
      (fun t : ℝ≥0 => sourceCommonClockPath (Y ω) (θ ω) t) :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
      (sourceCommonClockPath (X ω) (θ ω)).continuous
      (sourceCommonClockPath (Y ω) (θ ω)).continuous (funext hω)
  intro t
  exact congrFun he t

/-! Countable upper-level exhaustion. No upper moment or nonexplosion premise:
actual continuous paths on every compact interval have bounded range. -/
private theorem unstopped_source_physical_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) : X=ᵐ[μ]Y := by
  have hCount : ∀ᵐ ω : Ω ∂μ,∀ m : ℕ,∀ t : ℝ≥0,
      X ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) t)=
        Y ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) t) :=
    ae_all_iff.2 (fun m =>
      unstopped_upper_clock_paths_equal_ae μ F W hW p v X R I Y S J hX hY m)
  filter_upwards [hCount] with ω hω
  exact original_paths_eq_of_all_upper_clock_eq (X ω) (Y ω) hω

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
