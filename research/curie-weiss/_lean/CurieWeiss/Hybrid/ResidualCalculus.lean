module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual
public import CurieWeiss.PhaseSymmetry

import CurieWeiss.Canonical.Pilot.GreenPositivity

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
theorem hasDerivAt_integral_reducedSlope (β x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => ∫ r in (0 : ℝ)..y, CurieWeiss.reducedSlope β r)
      (CurieWeiss.reducedSlope β x) x := by
  have hc := CurieWeiss.continuousOn_reducedSlope β
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) ⟨hx.1.le, hx.2.le⟩
  have hi : IntervalIntegrable (CurieWeiss.reducedSlope β) volume 0 x :=
    (hc.mono hsub).intervalIntegrable
  have ho : ContinuousOn (CurieWeiss.reducedSlope β) (Ioo (-1 : ℝ) 1) :=
    hc.mono Ioo_subset_Icc_self
  have ha : ContinuousAt (CurieWeiss.reducedSlope β) x :=
    (continuous_id.sub (CurieWeiss.continuous_localTanh β)).continuousAt.div
      (continuous_const.sub (continuous_id.mul
        (CurieWeiss.continuous_localTanh β))).continuousAt
      (CurieWeiss.one_sub_mul_tanh_pos β x hx.1.le hx.2.le).ne'
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ho.stronglyMeasurableAtFilter isOpen_Ioo x hx) ha

theorem continuousOn_limitingPotential_raw (β : ℝ) :
    ContinuousOn (fun x : ℝ => ∫ r in (0 : ℝ)..x, CurieWeiss.reducedSlope β r)
      (Icc (-1 : ℝ) 1) := by
  have hi : IntervalIntegrable (CurieWeiss.reducedSlope β) volume (-1 : ℝ) 1 :=
    (CurieWeiss.continuousOn_reducedSlope β).intervalIntegrable_of_Icc (by norm_num)
  have hzero : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
    intervalIntegral.continuousOn_primitive_interval' hi hzero

theorem continuousOn_finiteResidual_raw (p : CurieWeiss.Physical.Parameters) :
    ContinuousOn (fun y : ℝ => (p.N : ℝ) *
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) y -
        ∫ r in (0 : ℝ)..y, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r) -
      Real.log (Real.cosh (CurieWeiss.Physical.beta p * y))) (Icc (-1 : ℝ) 1) := by
  have hV := CurieWeiss.Physical.exactPotential_continuousOn p
  have hL := continuousOn_limitingPotential_raw (CurieWeiss.Physical.beta p)
  have hH : Continuous (fun y : ℝ => Real.log (Real.cosh (CurieWeiss.Physical.beta p * y))) :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
      (fun y => (Real.cosh_pos _).ne'))
  exact (continuousOn_const.mul (hV.sub hL)).sub hH.continuousOn


/-- Rational slope bound on the complete physical interval, including endpoints. -/
theorem reducedSlope_abs_le_one (β x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |CurieWeiss.reducedSlope β x| ≤ 1 := by
  have ht : |CurieWeiss.localTanh β x| ≤ 1 := by
    simpa only [CurieWeiss.localTanh] using (Real.abs_tanh_lt_one (β * x)).le
  have ht' := abs_le.mp ht
  have hd := CurieWeiss.one_sub_mul_tanh_pos β x hx.1 hx.2
  rw [CurieWeiss.reducedSlope, abs_div, abs_of_pos hd]
  apply (div_le_one hd).2
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (by linarith only [hx.1] : 0 ≤ 1 + x)
      (by linarith only [ht'.2] : 0 ≤ 1 - CurieWeiss.localTanh β x)]
  · nlinarith only [mul_nonneg (by linarith only [hx.2] : 0 ≤ 1 - x)
      (by linarith only [ht'.1] : 0 ≤ 1 + CurieWeiss.localTanh β x)]

/-- Exact source D-infinity, using the endpoint-safe slope representation. -/
theorem limitingBarrierDifference_eq_integral_reducedSlope
    (p : CurieWeiss.Physical.Parameters) :
    CurieWeiss.limitingBarrierDifference (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) =
      ∫ x in (0 : ℝ)..CurieWeiss.Physical.s p,
        CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x -
          CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  unfold CurieWeiss.limitingBarrierDifference
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs.1.le] at hx
  have hi : x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hx.1], lt_of_le_of_lt hx.2 hs.2⟩
  simp only [CurieWeiss.limitingBarrierIntegrand, Real.tanh_neg]
  rw [← CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) x hi]
  ring

/-- Exact source B-delta; no finite-N correction has been dropped. -/
theorem phaseResidual_eq_integral_tanh_slope (p : CurieWeiss.Physical.Parameters) :
    CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) =
      ∫ x in (0 : ℝ)..CurieWeiss.Physical.s p,
        CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
          Real.tanh (CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x) ^ 2 := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  unfold CurieWeiss.phaseResidual CurieWeiss.phaseResidualIntegrand
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs.1.le] at hx
  have hi : x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hx.1], lt_of_le_of_lt hx.2 hs.2⟩
  dsimp only
  rw [CurieWeiss.reducedSlope_eq_tanh (CurieWeiss.Physical.beta p) x hi]

/-- The limiting potential difference is precisely D-infinity. -/
theorem limitingPotential_well_sub_F (p : CurieWeiss.Physical.Parameters) :
    limitingPotential p (CurieWeiss.Physical.wellCoordinate p) - CurieWeiss.Physical.wellF p =
      CurieWeiss.limitingBarrierDifference (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsub : Icc (0 : ℝ) (CurieWeiss.Physical.s p) ⊆ Ioo (-1 : ℝ) 1 :=
    fun x hx => ⟨by linarith only [hx.1], lt_of_le_of_lt hx.2 hs.2⟩
  have hf : IntervalIntegrable (CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p))
      volume 0 (CurieWeiss.Physical.s p) :=
    ((CurieWeiss.continuousOn_thermodynamicSlope (CurieWeiss.Physical.beta p)).mono hsub).intervalIntegrable_of_Icc hs.1.le
  have hz : IntervalIntegrable (CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p))
      volume 0 (CurieWeiss.Physical.s p) :=
    ((CurieWeiss.continuousOn_reducedSlope (CurieWeiss.Physical.beta p)).mono
      (fun x hx => Ioo_subset_Icc_self (hsub hx))).intervalIntegrable_of_Icc hs.1.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => CurieWeiss.hasDerivAt_entropyPotential (CurieWeiss.Physical.beta p) x
      (hsub (by simpa only [uIcc_of_le hs.1.le] using hx))) hf
  have hF : (∫ x in (0 : ℝ)..CurieWeiss.Physical.s p,
      CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) x) =
      CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) := by
    simpa only [CurieWeiss.entropyPotential_zero, sub_zero] using hFTC
  change (∫ x in (0 : ℝ)..CurieWeiss.Physical.s p,
      CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x) -
      CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) = _
  rw [limitingBarrierDifference_eq_integral_reducedSlope p,
    intervalIntegral.integral_sub hz hf, hF]

-- IMPLEMENTATION_BODY_END
end
end
end CurieWeiss.Hybrid
