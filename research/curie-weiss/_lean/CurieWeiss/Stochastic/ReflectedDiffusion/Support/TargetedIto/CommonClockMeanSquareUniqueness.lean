module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockEnergyLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockEnergyCoefficients
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockSquareFubini
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockSquareExpectationRegularity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Bases
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration GenericCells
noncomputable section

                                                                           
                                                                          
                                                       
private theorem continuous_nonneg_integral_gronwall_zero
    (f : ℝ≥0 → ℝ) (hf : Continuous f) (hn : ∀ t,0≤f t)
    (K : ℝ) (hK : 0≤K)
    (hBound : ∀ T : ℝ≥0,f T≤K*(∫ r in (0:ℝ)..(T:ℝ),f (Real.toNNReal r))) :
    ∀ T : ℝ≥0,f T=0 := by
  let E (r : ℝ) := f (Real.toNNReal r)
  let A (t : ℝ) := ∫ r in (0:ℝ)..t,E r
  have hEc : Continuous E := hf.comp continuous_real_toNNReal
  have hAc : Continuous A := (intervalIntegral.differentiable_integral_of_continuous hEc).continuous
  have hDeriv (x : ℝ) : HasDerivAt A (E x) x :=
    intervalIntegral.integral_hasDerivAt_right (hEc.intervalIntegrable _ _)
      hEc.aestronglyMeasurable.stronglyMeasurableAtFilter hEc.continuousAt
  have hAnonneg (x : ℝ) (hx : 0≤x) : 0≤A x :=
    intervalIntegral.integral_nonneg_of_forall hx (fun r => hn (Real.toNNReal r))
  intro T
  have hA0 : A 0=0 := by simp [A]
  have hAzero : ∀ x∈Icc (0:ℝ) (T:ℝ),A x=0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hAc.continuousOn
      (fun x _ => (hDeriv x).hasDerivWithinAt) hA0 (fun x hx => by
        have he := hBound (Real.toNNReal x)
        have hxb := hx.1
        have he' : E x≤K*A x := by
          simpa only [E,A,Real.coe_toNNReal x hxb] using he
        rw [Real.norm_eq_abs,abs_of_nonneg (hn (Real.toNNReal x)),
          Real.norm_eq_abs,abs_of_nonneg (hAnonneg x hxb)]
        exact he')
  have hAT : A (T:ℝ)=0 := hAzero T ⟨T.coe_nonneg,le_rfl⟩
  have he := hBound T
  change f T≤K*A (T:ℝ) at he
  rw [hAT,mul_zero] at he
  exact le_antisymm he (hn T)

/-! Actual source chain: energy is obtained from its genuine predecessor;
all coefficient, integrability and Fubini inputs are proved predecessors. -/
private theorem stopped_source_common_clock_integral_gronwall_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let e : ℝ≥0 → ℝ := fun t => ∫ ω : Ω,
      (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2 ∂μ;
    ∃ K : ℝ,0≤K ∧ ∀ T : ℝ≥0,e T≤K*(∫ r in (0:ℝ)..(T:ℝ),e (Real.toNNReal r)) := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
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
      (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
       CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hAint : Integrable A μ :=
    (stopped_source_common_clock_drift_energy_expectation_limit μ F W hW p v X R I Y S J hX hY T).2.1
  obtain ⟨hStop,hHN,hc,C,hC,hCB⟩ :=
    generic_stopped_source_common_clock_integrand_data μ F W p v X R I Y S J hX hY
  have hBint : Integrable B μ := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ
    (fun q ω => extendedSigma p (X ω q)-extendedSigma p (Y ω q)) hHN hc (2*C) (by positivity)
    (Filter.Eventually.of_forall hCB)).1
  have hZn (q : ℝ≥0) : Measurable[F q] (fun ω => X ω q-Y ω q) :=
    (hX.adaptedX q).sub (hY.adaptedX q)
  have hZc (ω : Ω) : Continuous (fun q : ℝ≥0 => X ω q-Y ω q) :=
    (X ω).continuous.sub (Y ω).continuous
  have hZB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|X ω q-Y ω q|≤1 := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    intro q
    apply abs_le.mpr
    constructor <;> linarith [(hx q).1,(hx q).2,(hy q).1,(hy q).2]
  have hDint : Integrable D μ := (generic_stopped_square_time_integral_expectation_limit μ F T θ hθ
    (fun q ω => X ω q-Y ω q) hZn hZc 1 zero_le_one hZB).1
  have hPoint : ∀ᵐ ω : Ω ∂μ,2*A ω+B ω≤K*D ω := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    let q := boundedClock (θ ω) T
    have cX : Continuous (fun r : ℝ => X ω (Real.toNNReal r)) :=
      (X ω).continuous.comp continuous_real_toNNReal
    have cY : Continuous (fun r : ℝ => Y ω (Real.toNNReal r)) :=
      (Y ω).continuous.comp continuous_real_toNNReal
    have cDrift : Continuous (fun r : ℝ =>
        (X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
        (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
         CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))) :=
      (cX.sub cY).mul (((CurieWeiss.continuous_exactDrift p.N (beta p)).comp cX).sub
        ((CurieWeiss.continuous_exactDrift p.N (beta p)).comp cY))
    have cSigma : Continuous (fun r : ℝ =>
        (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2) :=
      (((generic_extendedSigma_continuous p).comp cX).sub
        ((generic_extendedSigma_continuous p).comp cY)).pow 2
    have hLeft : IntervalIntegrable (fun r : ℝ =>
        2*((X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))*
          (CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
            CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r))))+
        (extendedSigma p (X ω (Real.toNNReal r))-extendedSigma p (Y ω (Real.toNNReal r)))^2)
        volume 0 (q:ℝ) :=
      ((cDrift.const_mul 2).add cSigma).intervalIntegrable (μ := volume) 0 (q:ℝ)
    have hRight : IntervalIntegrable (fun r : ℝ =>
        K*(X ω (Real.toNNReal r)-Y ω (Real.toNNReal r))^2) volume 0 (q:ℝ) :=
      (((cX.sub cY).pow 2).const_mul K).intervalIntegrable (μ := volume) 0 (q:ℝ)
    have hMono := intervalIntegral.integral_mono_on q.coe_nonneg hLeft hRight (fun r _ => by
      have h := hCoeff (X ω (Real.toNNReal r)) (Y ω (Real.toNNReal r))
      rw [extendedDrift,generic_physical_projection_agrees _ (hx _),
        extendedDrift,generic_physical_projection_agrees _ (hy _)] at h
      dsimp only [K]
      nlinarith [h])
    rw [intervalIntegral.integral_add ((cDrift.const_mul 2).intervalIntegrable (μ := volume) 0 (q:ℝ))
        (cSigma.intervalIntegrable (μ := volume) 0 (q:ℝ)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hMono
    exact hMono
  have hOuter : (∫ ω : Ω,2*A ω+B ω ∂μ)≤∫ ω : Ω,K*D ω ∂μ :=
    integral_mono_ae ((hAint.const_mul 2).add hBint) (hDint.const_mul K) hPoint
  rw [integral_add (hAint.const_mul 2) hBint,integral_const_mul,integral_const_mul] at hOuter
  have hEnergy := stopped_source_common_clock_energy_inequality μ F W hW p v X R I Y S J hX hY T
  have hExchange := stopped_source_common_clock_square_integral_exchange_le μ F W hW p v X R I Y S J hX hY T
  exact hEnergy.trans (hOuter.trans (mul_le_mul_of_nonneg_left hExchange hK))

private theorem stopped_source_common_clock_mean_square_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) :
    ∀ T : ℝ≥0,(∫ ω : Ω,
      (X ω (boundedClock (min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) T)-
       Y ω (boundedClock (min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) T))^2 ∂μ)=0 := by
  obtain ⟨hc,h0,hn⟩ := stopped_source_common_clock_square_expectation_regularity μ F p v
    W X R I Y S J hX hY
  obtain ⟨K,hK,hBound⟩ := stopped_source_common_clock_integral_gronwall_bound μ F W hW p v
    X R I Y S J hX hY
  exact continuous_nonneg_integral_gronwall_zero _ hc (fun t => (hn t).1) K hK hBound

private theorem stopped_source_common_clock_paths_equal_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) :
    ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
      X ω (boundedClock (min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) t)=
      Y ω (boundedClock (min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) t) := by
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hEach (t : ℝ≥0) : ∀ᵐ ω : Ω ∂μ,
      X ω (boundedClock (θ ω) t)=Y ω (boundedClock (θ ω) t) := by
    have hMeas : AEStronglyMeasurable (fun ω : Ω =>
        (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2) μ := by
      have hx := (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t).1
      have hy := (generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t).1
      exact (((hx.sub hy).pow_const 2).mono (F.le t) le_rfl).aestronglyMeasurable
    have hBound : ∀ᵐ ω : Ω ∂μ,‖(X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2‖≤1 := by
      filter_upwards [hX.physical,hY.physical] with ω hx hy
      let q := boundedClock (θ ω) t
      have hd : |X ω q-Y ω q|≤1 := by
        apply abs_le.mpr
        constructor <;> linarith [(hx q).1,(hx q).2,(hy q).1,(hy q).2]
      have hs := mul_self_le_mul_self (abs_nonneg (X ω q-Y ω q)) hd
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (X ω q-Y ω q)]
    have hInt := (integrable_const (1:ℝ)).mono' hMeas hBound
    have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hInt).1
      (stopped_source_common_clock_mean_square_zero μ F W hW p v X R I Y S J hX hY t)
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

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
