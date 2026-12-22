module

public import CurieWeiss.LimitingBarrier

/-!
Explicit uniform residual bounds for direct (18)-(19).

The actual negative phase profile has size at most delta*x on [0,s].
Together with tanh bounds this controls B_delta without a prefactor
expansion. The log-cosh bound follows from its derivative tanh.
These estimates retain the exact finite-N integral identity and do not
assume the Green comparison (17).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

noncomputable section

theorem reducedSlope_root_interval (δ s x : ℝ) (hs : s ∈ Ioo 0 1)
    (_hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    reducedSlope (1 + δ) x = -Real.tanh (negativePhaseProfile δ x) := by
  rw [reducedSlope_eq_tanh (1 + δ) x ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hs.2⟩]
  simp only [negativePhaseProfile, Real.tanh_neg, neg_neg]

theorem reducedSlope_profile_bound (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    reducedSlope (1 + δ) x ≤ 0 ∧ |reducedSlope (1 + δ) x| ≤ δ * x := by
  obtain ⟨hr, hrp, hpA, _⟩ := profile_bounds δ s x hδ hδ0 hs hroot hx
  have htn := tanh_nonneg_of_nonneg (negativePhaseProfile δ x) hr
  have htl := tanh_le_self (negativePhaseProfile δ x) hr
  rw [reducedSlope_root_interval δ s x hs hroot hx]
  constructor
  · exact neg_nonpos.mpr htn
  · simpa only [abs_neg, abs_of_nonneg htn] using le_trans htl (le_trans hrp hpA)

theorem phaseResidual_density_bound (δ s x : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) (hx : x ∈ Icc 0 s) :
    0 ≤ phaseResidualIntegrand (1 + δ) x ∧
      phaseResidualIntegrand (1 + δ) x ≤ (1 + δ) * δ ^ 2 * x ^ 3 := by
  have harg : 0 ≤ (1 + δ) * x := mul_nonneg (by linarith) hx.1
  have ht0 : 0 ≤ localTanh (1 + δ) x := tanh_nonneg_of_nonneg _ harg
  have ht : localTanh (1 + δ) x ≤ (1 + δ) * x := tanh_le_self _ harg
  have hz := (reducedSlope_profile_bound δ s x hδ hδ0 hs hroot hx).2
  have hz2 : reducedSlope (1 + δ) x ^ 2 ≤ (δ * x) ^ 2 := by
    nlinarith [sq_abs (reducedSlope (1 + δ) x), abs_nonneg (reducedSlope (1 + δ) x)]
  refine ⟨mul_nonneg ht0 (sq_nonneg _), ?_⟩
  calc
    phaseResidualIntegrand (1 + δ) x ≤ ((1 + δ) * x) * (δ * x) ^ 2 :=
      mul_le_mul ht hz2 (sq_nonneg _) harg
    _ = _ := by ring

theorem phaseResidual_uniform_bound (δ s : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100)
    (hs : s ∈ Ioo 0 1) (hroot : Real.artanh s = (1 + δ) * s) :
    0 ≤ phaseResidual (1 + δ) s ∧ phaseResidual (1 + δ) s ≤ 3 * δ ^ 4 := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], le_trans hx.2 hs.2.le⟩
  have hc : ContinuousOn (phaseResidualIntegrand (1 + δ)) (Icc (0 : ℝ) s) :=
    (continuous_localTanh (1 + δ)).continuousOn.mul
      (((continuousOn_reducedSlope (1 + δ)).mono hsub).pow 2)
  have hI : IntervalIntegrable (phaseResidualIntegrand (1 + δ)) volume 0 s :=
    hc.intervalIntegrable_of_Icc hs.1.le
  have hBI : IntervalIntegrable (fun x : ℝ => (1 + δ) * δ ^ 2 * x ^ 3) volume 0 s :=
    (by fun_prop : Continuous (fun x : ℝ => (1 + δ) * δ ^ 2 * x ^ 3)).intervalIntegrable 0 s
  have hn : 0 ≤ phaseResidual (1 + δ) s := intervalIntegral.integral_nonneg hs.1.le
    (fun x hx => (phaseResidual_density_bound δ s x hδ hδ0 hs hroot hx).1)
  have hb := intervalIntegral.integral_mono_on hs.1.le hI hBI
    (fun x hx => (phaseResidual_density_bound δ s x hδ hδ0 hs hroot hx).2)
  have hv : (∫ x in (0 : ℝ)..s, (1 + δ) * δ ^ 2 * x ^ 3) = (1 + δ) * δ ^ 2 * s ^ 4 / 4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [hv] at hb
  have hu := (curieWeiss_root_bounds δ s hδ hs hroot).2
  have hs4 : s ^ 4 ≤ 9 * δ ^ 2 := by
    convert pow_le_pow_left₀ (sq_nonneg s) hu 2 using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hs4
    (mul_nonneg (by linarith : 0 ≤ 1 + δ) (sq_nonneg δ))
  have hsmall := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 4 / 3) (pow_nonneg hδ.le 4)
  refine ⟨hn, ?_⟩
  change (∫ x in (0 : ℝ)..s, phaseResidualIntegrand (1 + δ) x) ≤ _
  nlinarith only [hb, hmul, hsmall]

theorem log_cosh_quadratic_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ Real.log (Real.cosh u) ∧ Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by
  let H : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.log (Real.cosh x)
  have hd (x : ℝ) : HasDerivAt H (x - Real.tanh x) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).sub
      ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne') using 1
    · funext y
      simp only [H, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, Real.tanh_eq_sinh_div_cosh]
      ring
  have hm : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact sub_tanh_nonneg x (interior_subset hx)
  have h := hm (by simp) hu hu
  have hn : 0 ≤ u ^ 2 / 2 - Real.log (Real.cosh u) := by simpa [H] using h
  exact ⟨Real.log_nonneg (Real.one_le_cosh u), by linarith only [hn]⟩

end

end CurieWeiss
