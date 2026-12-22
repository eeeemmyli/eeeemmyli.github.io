module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedProjectedClockEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperClockRegulatorL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                          
                                                                          
                                                                             
                                                                       
private theorem unstopped_source_upper_clock_drift_energy_expectation_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    let A : Ω → ℝ := fun ω => ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
      (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
      (extendedDrift p (X ω (Real.toNNReal r))-
        extendedDrift p (Y ω (Real.toNNReal r)));
    (∀ n : ℕ,Integrable (fun ω => unstoppedUpperDriftEnergySum p (X ω) (Y ω) (θ ω) T n) μ) ∧
    Integrable A μ ∧
    Tendsto (fun n => ∫ ω : Ω,unstoppedUpperDriftEnergySum p (X ω) (Y ω) (θ ω) T n ∂μ) atTop (𝓝 (∫ ω : Ω,A ω ∂μ)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  let G (ω : Ω) := unstoppedSourcePairProjectedDriftProfile p (X ω) (Y ω)
  let Q (n : ℕ) (ω : Ω) := unstoppedUpperDriftEnergySum p (X ω) (Y ω) (θ ω) T n
  let A (ω : Ω) := ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
    (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
      (extendedDrift p (X ω (Real.toNNReal r))-
       extendedDrift p (Y ω (Real.toNNReal r)))
  have hθ : IsStoppingTime F θ :=
    (unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).1
  obtain ⟨C,hC,hCB⟩ := generic_source_drift_global_bound p
  let H (ω : Ω) := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
  have hEq (n : ℕ) (ω : Ω) : Q n ω=sourceWeightedClockPrimitiveSum (H ω) (G ω) (θ ω) T n :=
    unstopped_upper_drift_sum_eq_stopped_test p (X ω) (Y ω) (θ ω) T n
  have hBounds : ∀ᵐ ω : Ω ∂μ,(∀ q : ℝ≥0,|H ω q|≤(m:ℝ)+2) ∧ (∀ q : ℝ≥0,|G ω q|≤2*C) := by
    filter_upwards [unstopped_source_upper_clock_difference_bound μ F p v W X R I Y S J hX hY m]
      with ω hd
    refine ⟨hd,fun q => ?_⟩
    exact (abs_sub _ _).trans (by linarith [hCB (X ω q),hCB (Y ω q)])
  have hIntegral (ω : Ω) : (∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
      H ω (Real.toNNReal r)*G ω (Real.toNNReal r))=A ω := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (boundedClock (θ ω) T).coe_nonneg] at hr
    change (X ω (boundedClock (θ ω) (Real.toNNReal r))-Y ω (boundedClock (θ ω) (Real.toNNReal r)))*
      G ω (Real.toNNReal r)=(X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*G ω (Real.toNNReal r)
    rw [bounded_source_clock_identity_before_horizon (θ ω) T r hr]
  have hDmeas (t : ℝ≥0) : Measurable (fun ω : Ω =>
      X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)) := by
    have hx := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t).1
    have hy := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t).1
    exact (hx.sub hy).mono (F.le t) le_rfl
  have hAmeas (t : ℝ≥0) : AEStronglyMeasurable (fun ω : Ω =>
      actualTimePrimitive (G ω) (boundedClock (θ ω) t)) μ := by
    have hx := generic_unstopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t
    have hy := generic_unstopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t
    have hm : Measurable (fun ω : Ω =>
        (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))-
        (I ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) t))-
        (R ω (boundedClock (θ ω) t)-S ω (boundedClock (θ ω) t))) :=
      (((hx.1.sub hy.1).sub (hx.2.2.sub hy.2.2)).sub (hx.2.1.sub hy.2.1)).mono (F.le t) le_rfl
    apply hm.aestronglyMeasurable.congr
    filter_upwards [unstopped_source_pair_clock_difference_equation p v μ F W X R I Y S J hX hY θ]
      with ω hω
    have h := hω t
    change X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)=
      actualTimePrimitive (G ω) (boundedClock (θ ω) t)+
        (I ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) t))+
        (R ω (boundedClock (θ ω) t)-S ω (boundedClock (θ ω) t)) at h
    linarith
  have hQmeas (n : ℕ) : AEStronglyMeasurable (Q n) μ := by
    have hcell (k : Fin (2^n)) : AEStronglyMeasurable (fun ω : Ω =>
        (X ω-Y ω) (boundedClock (θ ω) (dyadicLeft T n k).val)*
        (actualTimePrimitive (G ω) (boundedClock (θ ω) ((dyadicLeft T n k).val+dyadicStepWidth T n))-
         actualTimePrimitive (G ω) (boundedClock (θ ω) (dyadicLeft T n k).val))) μ :=
      (hDmeas (dyadicLeft T n k).val).aestronglyMeasurable.mul
        ((hAmeas ((dyadicLeft T n k).val+dyadicStepWidth T n)).sub (hAmeas (dyadicLeft T n k).val))
    have hFinite (s : Finset (Fin (2^n))) : AEStronglyMeasurable (fun ω : Ω =>
        ∑ k∈s,(X ω-Y ω) (boundedClock (θ ω) (dyadicLeft T n k).val)*
        (actualTimePrimitive (G ω) (boundedClock (θ ω) ((dyadicLeft T n k).val+dyadicStepWidth T n))-
         actualTimePrimitive (G ω) (boundedClock (θ ω) (dyadicLeft T n k).val))) μ := by
      induction s using Finset.induction_on with
      | empty => simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (0:ℝ)) μ)
      | @insert k s hk ih =>
        convert (hcell k).add ih using 1
        funext ω
        simp only [Finset.sum_insert hk,Pi.add_apply]
    exact hFinite Finset.univ
  have hBd (n : ℕ) : ∀ᵐ ω : Ω ∂μ,‖Q n ω‖≤((m:ℝ)+2)*(2*C)*(T:ℝ) := by
    filter_upwards [hBounds] with ω hω
    have h := source_weighted_clock_primitive_sum_abs_bound (H ω) (G ω) (θ ω) T n
      ((m:ℝ)+2) (2*C) (by positivity) (by positivity) hω.1 hω.2
    rw [hEq n ω]
    simpa only [Real.norm_eq_abs] using h
  have hLim : ∀ᵐ ω : Ω ∂μ,Tendsto (fun n => Q n ω) atTop (𝓝 (A ω)) := by
    filter_upwards [hBounds] with ω hω
    have h := source_weighted_clock_primitive_sum_tendsto (H ω) (G ω) (θ ω) T
      (2*C) (by positivity) hω.2
    rw [hIntegral ω] at h
    exact h.congr' (Filter.Eventually.of_forall (fun n => (hEq n ω).symm))
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hQmeas hLim
  have hAb : ∀ᵐ ω : Ω ∂μ,‖A ω‖≤((m:ℝ)+2)*(2*C)*(T:ℝ) := by
    filter_upwards [hLim,ae_all_iff.2 hBd] with ω hω hb
    exact le_of_tendsto (hω.norm) (Filter.Eventually.of_forall hb)
  have hConst : Integrable (fun _ : Ω => ((m:ℝ)+2)*(2*C)*(T:ℝ)) μ := integrable_const _
  refine ⟨fun n => hConst.mono' (hQmeas n) (hBd n),hConst.mono' hAm hAb,?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω => ((m:ℝ)+2)*(2*C)*(T:ℝ))
    hQmeas hConst hBd hLim


end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
