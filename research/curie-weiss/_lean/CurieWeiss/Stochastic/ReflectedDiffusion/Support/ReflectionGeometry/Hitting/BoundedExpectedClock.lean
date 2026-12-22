module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.BoundedClock
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! CONDITIONAL INTERNAL bridge only. The actual Green-Ito argument must
produce the uniform bounded-clock expectation estimate. No first-hit graph
node is closed by assuming that estimate here. Infinite values are retained
until finiteness of the ENNReal first moment has been established. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem integrable_of_bounded_clock_expectations
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (U : ℝ) (hU : 0≤U)
    (hbound : ∀ n : ℕ,(∫ W : Ω,(boundedStopClock (τ W) (n:ℝ≥0):ℝ) ∂μ)≤U) :
    (∫⁻ W : Ω,τ W ∂μ)≤ENNReal.ofReal U ∧
    (∀ᵐ W : Ω ∂μ,τ W≠∞) ∧
    Integrable (fun W : Ω => (τ W).toReal) μ ∧
    (∫ W : Ω,(τ W).toReal ∂μ)≤U := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n W => min (n:ℝ≥0∞) (τ W)
  have hfm (n : ℕ) : Measurable (F n) := measurable_const.min hτ
  have hInt (n : ℕ) : Integrable (fun W : Ω => (boundedStopClock (τ W) (n:ℝ≥0):ℝ)) μ := by
    have hm : Measurable (fun W : Ω => boundedStopClock (τ W) (n:ℝ≥0)) :=
      (measurable_const.min hτ).ennreal_toNNReal
    apply (integrable_const (n:ℝ)).mono' hm.coe_nnreal_real.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro W
    rw [Real.norm_eq_abs,abs_of_nonneg (boundedStopClock (τ W) (n:ℝ≥0)).coe_nonneg]
    exact_mod_cast boundedStopClock_le (τ W) (n:ℝ≥0)
  have hFb (n : ℕ) : (∫⁻ W : Ω,F n W ∂μ)≤ENNReal.ofReal U := by
    have he := (lintegral_coe_le_coe_iff_integral_le (hInt n)
      (b := NNReal.mk U hU)).2 (by simpa only [NNReal.coe_mk] using hbound n)
    rw [ENNReal.ofReal_eq_coe_nnreal hU]
    simpa only [F,boundedStopClock_coe,ENNReal.coe_natCast] using he
  have hmono : ∀ᵐ W : Ω ∂μ,Monotone (fun n => F n W) := by
    apply Filter.Eventually.of_forall
    intro W n m hnm
    exact min_le_min (by exact_mod_cast hnm) le_rfl
  have hconv : ∀ᵐ W : Ω ∂μ,Tendsto (fun n => F n W) atTop (𝓝 (τ W)) := by
    apply Filter.Eventually.of_forall
    intro W
    have hc := ENNReal.tendsto_nat_nhds_top.min (tendsto_const_nhds (x := τ W))
    simpa only [F,min_eq_right (le_top : τ W≤(∞:ℝ≥0∞))] using hc
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hfm n).aemeasurable) hmono hconv
  have hfirst : (∫⁻ W : Ω,τ W ∂μ)≤ENNReal.ofReal U :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hFb)
  have hne : (∫⁻ W : Ω,τ W ∂μ)≠∞ :=
    ne_of_lt (hfirst.trans_lt ENNReal.ofReal_lt_top)
  have hae : ∀ᵐ W : Ω ∂μ,τ W<∞ := ae_lt_top hτ hne
  refine ⟨hfirst,hae.mono (fun W hW => ne_of_lt hW),
    integrable_toReal_of_lintegral_ne_top hτ.aemeasurable hne,?_⟩
  rw [integral_toReal hτ.aemeasurable hae]
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfirst
  simpa only [ENNReal.toReal_ofReal hU] using hb

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
