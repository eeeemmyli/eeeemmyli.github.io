module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.GeneratorRemainder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual right initial derivative candidate. Does not assert full physical Markov property. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem actual_initial_generator_limit (p : Parameters) (start : State p)
    (f : State p → ℝ) (B : ℝ) (hB : ∀ i, |f i| ≤ B) :
    Tendsto (fun t : ℝ =>
      ((∫ ω : Sample p, f (stateAt p ω (Real.toNNReal t)) ∂sampleLaw p start)-f start)/t)
      (𝓝[>] (0:ℝ))
      (𝓝 (exitRate p start*((∫ j : State p, f j ∂embeddedKernel p start)-f start))) := by
  let a := exitRate p start
  let m := ∫ j : State p, f j ∂embeddedKernel p start
  let g : ℝ → ℝ := fun t => f start*Real.exp (-(a*t)) + m*(1-Real.exp (-(a*t)))
  let E : ℝ → ℝ := fun t => ∫ ω : Sample p, f (stateAt p ω (Real.toNNReal t)) ∂sampleLaw p start
  have he : HasDerivAt (fun t : ℝ => Real.exp (-(a*t))) (-a) 0 := by
    convert ((hasDerivAt_id (0:ℝ)).const_mul (-a)).exp using 1 <;> simp [neg_mul]
  have hd : HasDerivAt g (a*(m-f start)) 0 := by
    convert (he.const_mul (f start)).add (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub he).const_mul m) using 1 <;>
      (try dsimp [g]) <;> ring
  have hg : Tendsto (fun t : ℝ => (g t-f start)/t) (𝓝[>] (0:ℝ)) (𝓝 (a*(m-f start))) := by
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    simpa [slope_fun_def_field, g] using h
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ‖(E t-g t)/t‖ ≤ (2*B*(p.N:ℝ)^2)*t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have h := actual_semigroup_one_jump_quadratic p start f B hB (Real.toNNReal t)
    rw [Real.coe_toNNReal t htpos.le] at h
    change |E t-g t| ≤ 2*B*(p.N:ℝ)^2*t^2 at h
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htpos]
    apply (div_le_iff₀ htpos).mpr
    nlinarith
  have hzero : Tendsto (fun t : ℝ => (E t-g t)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' hbound
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun t : ℝ => (2*B*(p.N:ℝ)^2)*t) (𝓝[>] (0:ℝ))
        (𝓝 ((2*B*(p.N:ℝ)^2)*0)))
  have hsum := hzero.add hg
  have hfun : (fun t : ℝ => (E t-g t)/t+(g t-f start)/t) =
      (fun t : ℝ => (E t-f start)/t) := by
    funext t
    ring
  rw [hfun, zero_add] at hsum
  exact hsum

end
end CurieWeiss.Stochastic.CTMC
