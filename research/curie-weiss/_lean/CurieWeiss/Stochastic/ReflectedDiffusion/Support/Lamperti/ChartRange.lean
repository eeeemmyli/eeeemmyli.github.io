module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ChartPrimitive
import Mathlib.Topology.Order.IntermediateValue

/-! Exact affine tails and range of the finite-N source chart. These are
fixed-parameter analytic facts; no inverse, stochastic driver or SDE is assumed. -/
set_option autoImplicit false
open MeasureTheory CurieWeiss.Physical Set
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem lampertiChart_above_zero (p : Parameters) (x : ℝ) (hx : 0 ≤ x) :
    lampertiChart p x = lampertiChart p 0 + x *
      (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) 0 / (p.N : ℝ)))⁻¹ := by
  have hc := projected_inverse_noise_continuous p
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 x)
  have ht : (∫ y in (0 : ℝ)..x,
      (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection y) / (p.N : ℝ)))⁻¹) =
      x * (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) 0 / (p.N : ℝ)))⁻¹ := by
    calc
      _ = ∫ _y in (0 : ℝ)..x,
          (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) 0 / (p.N : ℝ)))⁻¹ := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx] at hy
        dsimp only
        rw [sourceProjection_of_right_le y hy.1]
      _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold lampertiChart
  rw [← hadd, ht]
  ring

private theorem lampertiChart_below_left (p : Parameters) (x : ℝ) (hx : x ≤ -1) :
    lampertiChart p x = -1 + (x+1) *
      (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (-1) / (p.N : ℝ)))⁻¹ := by
  unfold lampertiChart
  have ht : (∫ y in (-1 : ℝ)..x,
      (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection y) / (p.N : ℝ)))⁻¹) =
      (x+1) * (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (-1) / (p.N : ℝ)))⁻¹ := by
    calc
      _ = ∫ _y in (-1 : ℝ)..x,
          (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (-1) / (p.N : ℝ)))⁻¹ := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_ge hx] at hy
        dsimp only
        rw [sourceProjection_of_le_left y hy.2]
      _ = _ := by simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  rw [ht]

private theorem lampertiChart_surjective (p : Parameters) : Function.Surjective (lampertiChart p) := by
  intro y
  let sl : ℝ := Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (-1) / (p.N : ℝ))
  let sr : ℝ := Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) 0 / (p.N : ℝ))
  have hsl : 0 < sl := actual_noise_pos p (-1) (by norm_num)
  have hsr : 0 < sr := actual_noise_pos p 0 (by norm_num)
  let l : ℝ := -1 - |y+1| * sl
  let r : ℝ := |y-lampertiChart p 0| * sr
  have hl : l ≤ -1 := by dsimp [l]; nlinarith [abs_nonneg (y+1)]
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg _) hsr.le
  have hlv : lampertiChart p l = -1 - |y+1| := by
    rw [lampertiChart_below_left p l hl]
    change -1 + (l+1)*sl⁻¹ = _
    dsimp only [l]
    field_simp [hsl.ne'] <;> ring
  have hrv : lampertiChart p r = lampertiChart p 0 + |y-lampertiChart p 0| := by
    rw [lampertiChart_above_zero p r hr]
    change lampertiChart p 0 + r*sr⁻¹ = _
    dsimp only [r]
    field_simp [hsr.ne'] <;> ring
  have hlo : lampertiChart p l ≤ y := by rw [hlv]; linarith [neg_abs_le (y+1)]
  have hhi : y ≤ lampertiChart p r := by rw [hrv]; linarith [le_abs_self (y-lampertiChart p 0)]
  have hlr : l ≤ r := by linarith
  obtain ⟨x,hx,hxy⟩ := (intermediate_value_Icc hlr
    (lampertiChart_contDiff_one p).continuous.continuousOn) ⟨hlo,hhi⟩
  exact ⟨x,hxy⟩

private theorem lampertiChart_bijective (p : Parameters) : Function.Bijective (lampertiChart p) :=
  ⟨(lampertiChart_strictMono p).injective, lampertiChart_surjective p⟩

private theorem lampertiChart_inverse_point_existsUnique (p : Parameters) (y : ℝ) :
    ∃! x : ℝ, lampertiChart p x = y := by
  obtain ⟨x,hx⟩ := lampertiChart_surjective p y
  refine ⟨x,hx,?_⟩
  intro z hz
  exact (lampertiChart_strictMono p).injective (hz.trans hx.symm)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
