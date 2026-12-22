module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockWeightedPrimitive
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockSourceEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockRegulatorL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                   
                                                                                
private def sourcePairDriftProfile (p : Parameters) (X Y : ContinuousPath) : ContinuousPath :=
  ⟨fun q => CurieWeiss.exactDrift p.N (beta p) (X q)-CurieWeiss.exactDrift p.N (beta p) (Y q),
    ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp X.continuous).sub
      ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp Y.continuous)⟩

private theorem stopped_source_common_clock_drift_energy_expectation_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let A : Ω → ℝ := fun ω => ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
      (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
      (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
        CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)));
    (∀ n : ℕ,Integrable (fun ω => sourceWeightedClockPrimitiveSum (X ω-Y ω)
      (sourcePairDriftProfile p (X ω) (Y ω)) (θ ω) T n) μ) ∧
    Integrable A μ ∧
    Tendsto (fun n => ∫ ω : Ω,sourceWeightedClockPrimitiveSum (X ω-Y ω)
      (sourcePairDriftProfile p (X ω) (Y ω)) (θ ω) T n ∂μ) atTop (𝓝 (∫ ω : Ω,A ω ∂μ)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let G (ω : Ω) := sourcePairDriftProfile p (X ω) (Y ω)
  let Q (n : ℕ) (ω : Ω) := sourceWeightedClockPrimitiveSum (X ω-Y ω) (G ω) (θ ω) T n
  let A (ω : Ω) := ∫ r in (0:ℝ)..(boundedClock (θ ω) T:ℝ),
    (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
      (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
       CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  obtain ⟨C,hC,hCB⟩ := generic_source_drift_global_bound p
  have hBounds : ∀ᵐ ω : Ω ∂μ,(∀ q : ℝ≥0,|(X ω-Y ω) q|≤1) ∧ (∀ q : ℝ≥0,|G ω q|≤2*C) := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    constructor
    · intro q
      apply abs_le.mpr
      change -1≤X ω q-Y ω q ∧ X ω q-Y ω q≤1
      constructor <;> linarith [(hx q).1,(hx q).2,(hy q).1,(hy q).2]
    · intro q
      have hbx := hCB (X ω q)
      have hby := hCB (Y ω q)
      rw [extendedDrift,generic_physical_projection_agrees _ (hx q)] at hbx
      rw [extendedDrift,generic_physical_projection_agrees _ (hy q)] at hby
      exact (abs_sub _ _).trans (by linarith)
  have hDmeas (t : ℝ≥0) : Measurable (fun ω : Ω =>
      X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)) := by
    have hx := (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t).1
    have hy := (generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t).1
    exact (hx.sub hy).mono (F.le t) le_rfl
  have hAmeas (t : ℝ≥0) : AEStronglyMeasurable (fun ω : Ω =>
      actualTimePrimitive (G ω) (boundedClock (θ ω) t)) μ := by
    have hx := generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t
    have hy := generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t
    have hm : Measurable (fun ω : Ω =>
        (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))-
        (I ω (boundedClock (θ ω) t)-J ω (boundedClock (θ ω) t))-
        (R ω (boundedClock (θ ω) t)-S ω (boundedClock (θ ω) t))) :=
      (((hx.1.sub hy.1).sub (hx.2.2.sub hy.2.2)).sub (hx.2.1.sub hy.2.1)).mono (F.le t) le_rfl
    apply hm.aestronglyMeasurable.congr
    filter_upwards [stopped_source_common_clock_difference_equation p v μ F W X R I Y S J hX hY]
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
  have hBd (n : ℕ) : ∀ᵐ ω : Ω ∂μ,‖Q n ω‖≤2*C*(T:ℝ) := by
    filter_upwards [hBounds] with ω hω
    have h := source_weighted_clock_primitive_sum_abs_bound (X ω-Y ω) (G ω) (θ ω) T n
      1 (2*C) zero_le_one (by positivity) hω.1 hω.2
    simpa only [Real.norm_eq_abs,one_mul] using h
  have hLim : ∀ᵐ ω : Ω ∂μ,Tendsto (fun n => Q n ω) atTop (𝓝 (A ω)) := by
    filter_upwards [hBounds] with ω hω
    exact source_weighted_clock_primitive_sum_tendsto (X ω-Y ω) (G ω) (θ ω) T
      (2*C) (by positivity) hω.2
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hQmeas hLim
  have hAb : ∀ᵐ ω : Ω ∂μ,‖A ω‖≤2*C*(T:ℝ) := by
    filter_upwards [hLim,ae_all_iff.2 hBd] with ω hω hb
    exact le_of_tendsto (hω.norm) (Filter.Eventually.of_forall hb)
  have hConst : Integrable (fun _ : Ω => 2*C*(T:ℝ)) μ := integrable_const _
  refine ⟨fun n => hConst.mono' (hQmeas n) (hBd n),hConst.mono' hAm hAb,?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω => 2*C*(T:ℝ))
    hQmeas hConst hBd hLim

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
