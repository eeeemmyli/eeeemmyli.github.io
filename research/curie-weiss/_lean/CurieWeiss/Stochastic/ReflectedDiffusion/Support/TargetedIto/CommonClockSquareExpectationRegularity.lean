module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFirstZeroHit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedContinuousAdaptation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GenericCells
noncomputable section

                                                                          
                                                                            
                                                                               
                                              
private theorem stopped_source_common_clock_square_expectation_regularity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) :
    let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    let e : ℝ≥0 → ℝ := fun t => ∫ ω : Ω,
      (X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t))^2 ∂μ;
    Continuous e ∧ e 0=0 ∧ ∀ t : ℝ≥0,0≤e t ∧ e t≤1 := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  let Z (t : ℝ≥0) (ω : Ω) := X ω (boundedClock (θ ω) t)-Y ω (boundedClock (θ ω) t)
  let e (t : ℝ≥0) := ∫ ω : Ω,(Z t ω)^2 ∂μ
  have hθ : IsStoppingTime F θ :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  have hMeas (t : ℝ≥0) : AEStronglyMeasurable (fun ω : Ω => (Z t ω)^2) μ := by
    have hx := (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hX θ hθ t).1
    have hy := (generic_stopped_source_random_clock_raw_adaptation μ F p v W Y S J hY θ hθ t).1
    exact (((hx.sub hy).pow_const 2).mono (F.le t) le_rfl).aestronglyMeasurable
  have hBound (t : ℝ≥0) : ∀ᵐ ω : Ω ∂μ,‖(Z t ω)^2‖≤1 := by
    filter_upwards [hX.physical,hY.physical] with ω hx hy
    let q := boundedClock (θ ω) t
    have hz : |X ω q-Y ω q|≤1 := by
      apply abs_le.mpr
      constructor <;> linarith [(hx q).1,(hx q).2,(hy q).1,(hy q).2]
    have hs := mul_self_le_mul_self (abs_nonneg (X ω q-Y ω q)) hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (X ω q-Y ω q)]
  have hPath (ω : Ω) : Continuous (fun t : ℝ≥0 => (Z t ω)^2) := by
    let P := sourceCommonClockPath (X ω) (θ ω)-sourceCommonClockPath (Y ω) (θ ω)
    exact P.continuous.pow 2
  have hCont : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto (fun q : ℝ≥0 => ∫ ω : Ω,(Z q ω)^2 ∂μ) (𝓝 t)
      (𝓝 (∫ ω : Ω,(Z t ω)^2 ∂μ))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    · exact Filter.Eventually.of_forall hMeas
    · exact Filter.Eventually.of_forall hBound
    · exact integrable_const 1
    · exact Filter.Eventually.of_forall (fun ω => (hPath ω).continuousAt.tendsto)
  have hZero : e 0=0 := by
    have he : (fun ω : Ω => (Z 0 ω)^2)=ᵐ[μ](fun _ : Ω => (0:ℝ)) := by
      filter_upwards [hX.initial,hY.initial] with ω hx hy
      simp [Z,boundedClock,hx,hy]
    exact (integral_congr_ae he).trans (by simp)
  refine ⟨hCont,hZero,fun t => ⟨integral_nonneg (fun ω => sq_nonneg _),?_⟩⟩
  have hInt : Integrable (fun ω : Ω => (Z t ω)^2) μ :=
    (integrable_const (1:ℝ)).mono' (hMeas t) (hBound t)
  have hLe : (∫ ω : Ω,(Z t ω)^2 ∂μ)≤∫ _ω : Ω,(1:ℝ) ∂μ := by
    apply integral_mono_ae hInt (integrable_const 1)
    filter_upwards [hBound t] with ω hω
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hω)
  simpa using hLe

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
