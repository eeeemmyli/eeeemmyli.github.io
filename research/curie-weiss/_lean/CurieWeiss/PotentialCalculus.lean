module

public import CurieWeiss.PhaseGauge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Connect the slope algebra to the actual integral potential and entropy phase.

The physical diffusion amplitude is positive on [-1,1]. Thus its quotient
slope is continuous there and FTC differentiates the integral potential on
(-1,1), without replacing the finite-N coefficients. The entropy derivative
is checked from the explicit logarithmic formula. These results identify the
algebraic adjusted-slope identity with the derivative of U-F.

No localization, uniform error estimate or stochastic MFPT is asserted.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss

noncomputable section

def entropyPotential (β x : ℝ) : ℝ :=
  ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2 - β * x ^ 2 / 2

theorem entropyPotential_zero (β : ℝ) : entropyPotential β 0 = 0 := by
  simp [entropyPotential]

theorem artanh_eq_log_difference (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    Real.artanh x = (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
  rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (ne_of_gt (by linarith [hx.1] : 0 < 1 + x))
      (ne_of_gt (by linarith [hx.2] : 0 < 1 - x))]
  ring

theorem hasDerivAt_artanh_exact (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have hpp : 0 < 1 + x := by linarith [hx.1]
  have hmp : 0 < 1 - x := by linarith [hx.2]
  have hp : 1 + x ≠ 0 := ne_of_gt hpp
  have hm : 1 - x ≠ 0 := ne_of_gt hmp
  have hd := (((hasDerivAt_id x).const_add 1).log hp).sub
    (((hasDerivAt_id x).const_sub 1).log hm)
  have hder : HasDerivAt
      (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / 2)
      (1 / (1 - x ^ 2)) x := by
    convert hd.div_const 2 using 1
    · funext y
      simp only [Pi.sub_apply, id_eq]
    · have hsp : 0 < 1 - x ^ 2 := by nlinarith only [mul_pos hpp hmp]
      have hs := hsp.ne'
      simp only [id_eq]
      field_simp [hp, hm, hs]
      ring
  apply hder.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact artanh_eq_log_difference y hy

theorem hasDerivAt_entropyPotential (β x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (entropyPotential β) (thermodynamicSlope β x) x := by
  have hp : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1] : 0 < 1 + x)
  have hm : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2] : 0 < 1 - x)
  have dp := (hasDerivAt_id x).const_add 1
  have dm := (hasDerivAt_id x).const_sub 1
  have hd := ((dp.mul (dp.log hp)).add (dm.mul (dm.log hm))).div_const 2
  have hquad := (((hasDerivAt_id x).pow 2).const_mul β).div_const 2
  convert hd.sub hquad using 1
  · funext y
    simp only [entropyPotential, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
  · rw [thermodynamicSlope, artanh_eq_log_difference x hx]
    simp only [id_eq]
    field_simp [hp, hm]
    ring

theorem continuous_exactDrift (N : ℕ) (β : ℝ) : Continuous (exactDrift N β) := by
  unfold exactDrift upwardExtension downwardExtension
  apply Continuous.mul continuous_const
  apply Continuous.sub
  · exact ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 4).mul
      (continuous_const.add (continuous_tanh_exact.comp
        (continuous_const.mul (continuous_id.add continuous_const))))
  · exact ((continuous_const.mul (continuous_const.add continuous_id)).div_const 4).mul
      (continuous_const.sub (continuous_tanh_exact.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))

theorem continuous_exactAmplitude (N : ℕ) (β : ℝ) : Continuous (exactAmplitude N β) := by
  unfold exactAmplitude upwardExtension downwardExtension
  apply Continuous.mul continuous_const
  apply Continuous.add
  · exact ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 4).mul
      (continuous_const.add (continuous_tanh_exact.comp
        (continuous_const.mul (continuous_id.add continuous_const))))
  · exact ((continuous_const.mul (continuous_const.add continuous_id)).div_const 4).mul
      (continuous_const.sub (continuous_tanh_exact.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))

theorem continuousOn_exactPotentialSlope (N : ℕ) (β : ℝ) (hN : 0 < N) :
    ContinuousOn (fun x => -exactDrift N β x / exactAmplitude N β x) (Icc (-1) 1) := by
  apply (continuous_exactDrift N β).neg.continuousOn.div
    (continuous_exactAmplitude N β).continuousOn
  intro x hx
  exact ne_of_gt (exactAmplitude_pos N β x hN hx.1 hx.2)

theorem hasDerivAt_exactPotential (N : ℕ) (β x : ℝ) (hN : 0 < N)
    (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (exactPotential N β) (-exactDrift N β x / exactAmplitude N β x) x := by
  have hcont := continuousOn_exactPotentialSlope N β hN
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) ⟨hx.1.le, hx.2.le⟩
  have hi : IntervalIntegrable (fun y => -exactDrift N β y / exactAmplitude N β y)
      volume 0 x := (hcont.mono hsub).intervalIntegrable
  have ho : ContinuousOn (fun y => -exactDrift N β y / exactAmplitude N β y)
      (Ioo (-1 : ℝ) 1) := hcont.mono Ioo_subset_Icc_self
  have ha : ContinuousAt (fun y => -exactDrift N β y / exactAmplitude N β y) x :=
    (continuous_exactDrift N β).continuousAt.neg.div
      (continuous_exactAmplitude N β).continuousAt
      (ne_of_gt (exactAmplitude_pos N β x hN hx.1.le hx.2.le))
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ho.stronglyMeasurableAtFilter isOpen_Ioo x hx) ha

theorem hasDerivAt_log_cosh (β x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (Real.cosh (β * y))) (β * localTanh β x) x := by
  have hd := ((Real.hasDerivAt_cosh (β * x)).comp x
    ((hasDerivAt_id x).const_mul β)).log (ne_of_gt (Real.cosh_pos _))
  convert hd using 1
  · funext y
    rfl
  · change β * localTanh β x = Real.sinh (β * x) * (β * 1) / Real.cosh (β * x)
    rw [localTanh, Real.tanh_eq_sinh_div_cosh]
    ring

theorem hasDerivAt_adjusted_phase_difference (N : ℕ) (β x : ℝ) (hN : 0 < N)
    (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (fun y => adjustedPotential N β (exactPotential N β) y - entropyPotential β y)
      ((reducedSlope β x - thermodynamicSlope β x) +
        (finiteQ N β - β / (N : ℝ)) * localTanh β x -
        finiteQ N β * localTanh β x * reducedSlope β x ^ 2 -
        finiteQ N β ^ 2 * localTanh β x ^ 2 * reducedSlope β x *
          (1 - reducedSlope β x ^ 2) /
          (1 + finiteQ N β * localTanh β x * reducedSlope β x)) x := by
  have hd := ((hasDerivAt_exactPotential N β x hN hx).sub
    ((hasDerivAt_log_cosh β x).div_const (N : ℝ))).sub
      (hasDerivAt_entropyPotential β x hx)
  convert hd using 1
  · funext y
    simp only [adjustedPotential, Pi.sub_apply]
  · rw [← exact_adjusted_slope_difference N β x hN hx.1.le hx.2.le]
    ring

end

end CurieWeiss
