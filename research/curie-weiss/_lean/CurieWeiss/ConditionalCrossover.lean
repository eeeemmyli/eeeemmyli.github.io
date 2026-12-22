module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

/-!
CONDITIONAL limit consequences of the quantitative logarithmic estimate Q24.

Intuition: for bounded L the error tends to zero. For L tending to infinity,
the coefficient of L is eventually positive and the remaining error is bounded.
Strategy: the squeeze theorem proves the bounded-L limit; an eventual lower
bound (3/80)L-1 proves divergence without requiring delta*L to vanish.

The quantitative error estimate and positivity of R are EXPLICIT HYPOTHESES.
This module does not establish that R is the actual Curie-Weiss MFPT ratio,
nor does it prove the uniform estimate from the model. No custom axiom or
placeholder is used. In applications K=N*delta^2 and L=N*delta^5.
-/

public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace CurieWeiss.Conditional

theorem ratio_limit_of_uniform_log_error
    (R delta K L : ℕ → ℝ) (C ell : ℝ)
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)
    (hL : Tendsto L atTop (𝓝 ell))
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hbound : ∀ᶠ n in atTop,
      |Real.log (R n) - (3 / 40 : ℝ) * L n| ≤
        C * (delta n * L n + delta n ^ 4 + 1 / K n)) :
    Tendsto R atTop (𝓝 (Real.exp ((3 / 40 : ℝ) * ell))) := by
  have hinv : Tendsto (fun n => 1 / K n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hK)
  have hmajorant : Tendsto
      (fun n => C * (delta n * L n + delta n ^ 4 + 1 / K n)) atTop (𝓝 0) := by
    simpa using (((hdelta.mul hL).add (hdelta.pow 4)).add hinv).const_mul C
  have herr : Tendsto (fun n => Real.log (R n) - (3 / 40 : ℝ) * L n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hmajorant
    exact hbound.mono (fun n hn => by simpa only [Real.norm_eq_abs] using hn)
  have hlog : Tendsto (fun n => Real.log (R n)) atTop (𝓝 ((3 / 40 : ℝ) * ell)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add (hL.const_mul (3 / 40 : ℝ))
  have hexp := (Real.continuous_exp.tendsto ((3 / 40 : ℝ) * ell)).comp hlog
  exact hexp.congr' (hR.mono (fun n hn => Real.exp_log hn))

theorem crossover_zero
    (R delta K L : ℕ → ℝ) (C : ℝ)
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)
    (hL : Tendsto L atTop (𝓝 0))
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hbound : ∀ᶠ n in atTop,
      |Real.log (R n) - (3 / 40 : ℝ) * L n| ≤
        C * (delta n * L n + delta n ^ 4 + 1 / K n)) :
    Tendsto R atTop (𝓝 1) := by
  simpa using ratio_limit_of_uniform_log_error R delta K L C 0 hdelta hK hL hR hbound

theorem crossover_finite
    (R delta K L : ℕ → ℝ) (C ell : ℝ) (hell : 0 < ell)
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)
    (hL : Tendsto L atTop (𝓝 ell))
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hbound : ∀ᶠ n in atTop,
      |Real.log (R n) - (3 / 40 : ℝ) * L n| ≤
        C * (delta n * L n + delta n ^ 4 + 1 / K n)) :
    Tendsto R atTop (𝓝 (Real.exp ((3 / 40 : ℝ) * ell))) ∧
      1 < Real.exp ((3 / 40 : ℝ) * ell) := by
  refine ⟨ratio_limit_of_uniform_log_error R delta K L C ell hdelta hK hL hR hbound, ?_⟩
  exact Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) hell)

theorem crossover_infinity
    (R delta K L : ℕ → ℝ) (C : ℝ)
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)
    (hL : Tendsto L atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hbound : ∀ᶠ n in atTop,
      |Real.log (R n) - (3 / 40 : ℝ) * L n| ≤
        C * (delta n * L n + delta n ^ 4 + 1 / K n)) :
    Tendsto R atTop atTop := by
  have hinv : Tendsto (fun n => 1 / K n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hK)
  have hcd : Tendsto (fun n => C * delta n) atTop (𝓝 0) := by
    simpa using hdelta.const_mul C
  have htail : Tendsto (fun n => C * (delta n ^ 4 + 1 / K n)) atTop (𝓝 0) := by
    simpa using ((hdelta.pow 4).add hinv).const_mul C
  have hsmall : ∀ᶠ n in atTop, C * delta n < (3 / 80 : ℝ) :=
    hcd.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 80))
  have htailSmall : ∀ᶠ n in atTop, C * (delta n ^ 4 + 1 / K n) < 1 :=
    htail.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hLnonneg : ∀ᶠ n in atTop, 0 ≤ L n :=
    hL.eventually (eventually_ge_atTop 0)
  have hlower : ∀ᶠ n in atTop, (3 / 80 : ℝ) * L n - 1 ≤ Real.log (R n) := by
    filter_upwards [hbound, hsmall, htailSmall, hLnonneg] with n hb hs ht hl
    have hcoeff := mul_le_mul_of_nonneg_right hs.le hl
    have he := (abs_le.mp hb).1
    nlinarith only [he, hcoeff, ht]
  have hmain : Tendsto (fun n => (3 / 80 : ℝ) * L n) atTop atTop :=
    hL.const_mul_atTop (by norm_num)
  have hmainSub : Tendsto (fun n => (3 / 80 : ℝ) * L n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      hmain.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1)))
  have hlog : Tendsto (fun n => Real.log (R n)) atTop atTop :=
    tendsto_atTop_mono' atTop hlower hmainSub
  have hexp := Real.tendsto_exp_atTop.comp hlog
  exact hexp.congr' (hR.mono (fun n hn => Real.exp_log hn))

end CurieWeiss.Conditional
