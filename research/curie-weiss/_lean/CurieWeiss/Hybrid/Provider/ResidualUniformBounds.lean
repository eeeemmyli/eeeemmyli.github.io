module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual
public import CurieWeiss.Hybrid.ResidualCalculus

import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison
import CurieWeiss.Hybrid.Frozen.ResidualZero
import CurieWeiss.Hybrid.Frozen.ResidualHasDerivAt

open MeasureTheory Set

namespace CurieWeiss.Hybrid.Provider.ResidualUniformBounds
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
private theorem quotient_gap_bound (n β q t z : ℝ)
    (hn : 1 ≤ n) (hβ : |β| ≤ 2) (hq0 : 0 ≤ q)
    (hqsmall : q ≤ 1 / 1000) (hq : q ≤ 2 / n)
    (herr : |n * q - β| ≤ 1 / n) (ht : |t| ≤ 1) (hz : |z| ≤ 1) :
    |n * q / (1 + q * t * z) - β| ≤ 10 / n := by
  have hn0 : 0 < n := by linarith only [hn]
  have htz : |t * z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ht hz (abs_nonneg z) (by norm_num)).trans (by norm_num)
  have hqz : |q * t * z| ≤ q := by
    rw [mul_assoc, abs_mul, abs_of_nonneg hq0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htz hq0
  have hd : (1 / 2 : ℝ) ≤ 1 + q * t * z := by
    have h := (abs_le.mp hqz).1
    linarith only [h, hqsmall]
  have hd0 : 0 < 1 + q * t * z := lt_of_lt_of_le (by norm_num) hd
  have hnum : |(n * q - β) - β * (q * t * z)| ≤ 5 / n := by
    calc
      _ ≤ |n * q - β| + |β * (q * t * z)| := abs_sub _ _
      _ = |n * q - β| + |β| * |q * t * z| := by rw [abs_mul]
      _ ≤ 1 / n + 2 * q := add_le_add herr (mul_le_mul hβ hqz (abs_nonneg _) (by norm_num))
      _ ≤ 1 / n + 2 * (2 / n) := by gcongr
      _ = 5 / n := by ring
  have heq : n * q / (1 + q * t * z) - β =
      ((n * q - β) - β * (q * t * z)) / (1 + q * t * z) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hd0]
  apply (div_le_iff₀ hd0).2
  calc
    _ ≤ 5 / n := hnum
    _ = (10 / n) * (1 / 2) := by ring
    _ ≤ (10 / n) * (1 + q * t * z) :=
      mul_le_mul_of_nonneg_left hd (div_nonneg (by norm_num) hn0.le)

private theorem residual_factor_bound (t z u : ℝ)
    (ht : |t| ≤ 1) (hz : |z| ≤ 1) :
    |t * (1 - z ^ 2) * u| ≤ |u| := by
  have hz2 : z ^ 2 ≤ 1 := by nlinarith only [(abs_le.mp hz).1, (abs_le.mp hz).2]
  have hfactor : |1 - z ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz2)]
    linarith only [sq_nonneg z]
  rw [abs_mul, abs_mul]
  have h := mul_le_mul ht hfactor (abs_nonneg _) (by norm_num)
  nlinarith only [h, abs_nonneg u]

private def den (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  1 + CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) *
    CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
    CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x

private def remainder (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
    (1 - CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2) *
    ((p.N : ℝ) * CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) / den p x -
      CurieWeiss.Physical.beta p)

private theorem quotient_bound (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(p.N : ℝ) * CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) / den p x -
      CurieWeiss.Physical.beta p| ≤ 10 / (p.N : ℝ) := by
  let n : ℝ := p.N
  let b := CurieWeiss.Physical.beta p
  let q := CurieWeiss.finiteQ p.N b
  let t := CurieWeiss.localTanh b x
  let z := CurieWeiss.reducedSlope b x
  have hn : 0 < n := Nat.cast_pos.mpr p.N_pos
  have hn1 : 1 ≤ n := by
    change (1 : ℝ) ≤ (p.N : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt p.N_pos)
  have hb0 : 0 ≤ b := by dsimp [b, CurieWeiss.Physical.beta]; linarith only [p.delta_pos]
  have hb2 : b ≤ 2 := by dsimp [b, CurieWeiss.Physical.beta]; linarith only [p.delta_le]
  have hqb := CurieWeiss.Physical.centered_q_bounds p hK
  have hq0 : 0 ≤ q := hqb.1
  have hqsmall : q ≤ 1 / 1000 := hqb.2.1
  have hqerr : |q-b/n| ≤ 1/n^3 := hqb.2.2
  have hqmesh : q ≤ 2/n :=
    (CurieWeiss.tanh_le_self _ (div_nonneg hb0 hn.le)).trans
      (div_le_div_of_nonneg_right hb2 hn.le)
  have hNq2 : |n*q-b| ≤ 1/n^2 := by
    calc
      _ = |n*(q-b/n)| := by congr 1; field_simp [hn.ne']
      _ = n*|q-b/n| := by rw [abs_mul, abs_of_pos hn]
      _ ≤ n*(1/n^3) := mul_le_mul_of_nonneg_left hqerr hn.le
      _ = 1/n^2 := by field_simp [hn.ne']
  have hNq : |n*q-b| ≤ 1/n := hNq2.trans
    (one_div_le_one_div_of_le hn (by nlinarith only [hn1] : n ≤ n^2))
  have ht : |t| ≤ 1 := by
    simpa only [t, CurieWeiss.localTanh] using (Real.abs_tanh_lt_one (b*x)).le
  have hz : |z| ≤ 1 := CurieWeiss.Hybrid.reducedSlope_abs_le_one b x hx
  exact quotient_gap_bound n b q t z hn1
    (by rw [abs_of_nonneg hb0]; exact hb2) hq0 hqsmall hqmesh hNq ht hz

private theorem remainder_bound (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |remainder p x| ≤ 10/(p.N : ℝ) := by
  have ht : |CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x| ≤ 1 := by
    simpa only [CurieWeiss.localTanh] using
      (Real.abs_tanh_lt_one (CurieWeiss.Physical.beta p*x)).le
  have hz := CurieWeiss.Hybrid.reducedSlope_abs_le_one (CurieWeiss.Physical.beta p) x hx
  exact (residual_factor_bound _ _ _ ht hz).trans (quotient_bound p hK x hx)

private theorem remainder_continuousOn (p : CurieWeiss.Physical.Parameters) :
    ContinuousOn (remainder p) (Icc (-1 : ℝ) 1) := by
  have ht := (CurieWeiss.continuous_localTanh (CurieWeiss.Physical.beta p)).continuousOn
    (s := Icc (-1 : ℝ) 1)
  have hz := CurieWeiss.continuousOn_reducedSlope (CurieWeiss.Physical.beta p)
  have hd : ContinuousOn (den p) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.add ((continuousOn_const.mul ht).mul hz)
  have hq : ContinuousOn (fun x => (p.N : ℝ)*
      CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p)/den p x)
      (Icc (-1 : ℝ) 1) := by
    apply continuousOn_const.div hd
    intro x hx
    exact (CurieWeiss.reduced_denominator_pos p.N (CurieWeiss.Physical.beta p)
      x p.N_pos hx.1 hx.2).ne'
  exact (ht.mul (continuousOn_const.sub (hz.pow 2))).mul (hq.sub continuousOn_const)

private def residualRaw (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  (p.N : ℝ) * (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x -
    ∫ r in (0 : ℝ)..x, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r) -
    Real.log (Real.cosh (CurieWeiss.Physical.beta p*x))

private def derivativeRaw (p : CurieWeiss.Physical.Parameters) (x : ℝ) : ℝ :=
  -CurieWeiss.Physical.beta p * CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
    CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2 + remainder p x

private theorem derivative_continuousOn (p : CurieWeiss.Physical.Parameters) :
    ContinuousOn (derivativeRaw p) (Icc (-1 : ℝ) 1) := by
  have ht := (CurieWeiss.continuous_localTanh (CurieWeiss.Physical.beta p)).continuousOn
    (s := Icc (-1 : ℝ) 1)
  have hz := CurieWeiss.continuousOn_reducedSlope (CurieWeiss.Physical.beta p)
  exact ((continuousOn_const.mul ht).mul (hz.pow 2)).add (remainder_continuousOn p)

private theorem integral_derivative (p : CurieWeiss.Physical.Parameters) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, derivativeRaw p y) = residualRaw p x := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) hx
  have hFTC : (∫ y in (0 : ℝ)..x, derivativeRaw p y) = residualRaw p x - residualRaw p 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((CurieWeiss.Hybrid.continuousOn_finiteResidual_raw p).mono hsub)
    · intro y hy
      have hym : y ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (le_min (by norm_num) hx.1) hy.1,
         lt_of_lt_of_le hy.2 (max_le (by norm_num) hx.2)⟩
      exact (CurieWeiss.Hybrid.residual_hasDerivAt p y hym).hasDerivWithinAt
    · exact ((derivative_continuousOn p).mono hsub).intervalIntegrable
  have hzero : residualRaw p 0 = 0 := CurieWeiss.Hybrid.residual_zero p
  simpa only [hzero, sub_zero] using hFTC

private theorem integral_remainder_at_s (p : CurieWeiss.Physical.Parameters) :
    (∫ y in (0 : ℝ)..CurieWeiss.Physical.s p, remainder p y) =
      residualRaw p (CurieWeiss.Physical.s p) + CurieWeiss.Physical.beta p *
        CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsub : uIcc (0 : ℝ) (CurieWeiss.Physical.s p) ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) ⟨by linarith only [hs.1], hs.2.le⟩
  have hBcont : ContinuousOn (CurieWeiss.phaseResidualIntegrand (CurieWeiss.Physical.beta p))
      (Icc (-1 : ℝ) 1) :=
    (CurieWeiss.continuous_localTanh (CurieWeiss.Physical.beta p)).continuousOn.mul
      ((CurieWeiss.continuousOn_reducedSlope (CurieWeiss.Physical.beta p)).pow 2)
  have hiB : IntervalIntegrable (CurieWeiss.phaseResidualIntegrand (CurieWeiss.Physical.beta p)) volume 0 (CurieWeiss.Physical.s p) := (hBcont.mono hsub).intervalIntegrable
  have hiR : IntervalIntegrable (remainder p) volume 0 (CurieWeiss.Physical.s p) := ((remainder_continuousOn p).mono hsub).intervalIntegrable
  have heq : derivativeRaw p = fun y =>
      (-CurieWeiss.Physical.beta p) *
        CurieWeiss.phaseResidualIntegrand (CurieWeiss.Physical.beta p) y + remainder p y := by
    funext y
    simp only [derivativeRaw, CurieWeiss.phaseResidualIntegrand]
    ring
  have hFTC := integral_derivative p (CurieWeiss.Physical.s p)
    ⟨by linarith only [hs.1], hs.2.le⟩
  rw [heq, intervalIntegral.integral_add (hiB.const_mul _) hiR,
    intervalIntegral.integral_const_mul] at hFTC
  change (-CurieWeiss.Physical.beta p) *
    CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) +
      (∫ y in (0 : ℝ)..CurieWeiss.Physical.s p, remainder p y) = _ at hFTC
  linarith only [hFTC]

private theorem corrected_residual_bound (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) :
    |residualRaw p (CurieWeiss.Physical.s p) + CurieWeiss.Physical.beta p *
      CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)| ≤
      10 / (p.N : ℝ) := by
  have hs := CurieWeiss.Physical.s_mem_Ioo p
  have hsub : uIcc (0 : ℝ) (CurieWeiss.Physical.s p) ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc (by norm_num) ⟨by linarith only [hs.1], hs.2.le⟩
  rw [← integral_remainder_at_s p]
  have hbound : |∫ y in (0 : ℝ)..CurieWeiss.Physical.s p, remainder p y| ≤
      (10 / (p.N : ℝ)) * |CurieWeiss.Physical.s p| := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := remainder p) (a := (0 : ℝ)) (b := CurieWeiss.Physical.s p) (C := 10 / (p.N : ℝ))
        (fun y hy => by
          simpa only [Real.norm_eq_abs] using remainder_bound p hK y
            (hsub (uIoc_subset_uIcc hy))))
  have hsa : |CurieWeiss.Physical.s p| ≤ 1 := by
    rw [abs_of_pos hs.1]
    exact hs.2.le
  have hc : 0 ≤ 10 / (p.N : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact hbound.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsa hc)


private theorem derivative_bound (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |derivativeRaw p x| ≤ 12 := by
  have hn : 1 ≤ (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hn0 : 0 < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hb : |CurieWeiss.Physical.beta p| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [CurieWeiss.Physical.beta]; linarith only [p.delta_pos])]
    dsimp [CurieWeiss.Physical.beta]
    linarith only [p.delta_le]
  have ht : |CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x| ≤ 1 := by
    exact (Real.abs_tanh_lt_one _).le
  have hz := CurieWeiss.Hybrid.reducedSlope_abs_le_one (CurieWeiss.Physical.beta p) x hx
  have hz2 : |CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x| ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hlead : |-(CurieWeiss.Physical.beta p) *
      CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
      CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_pow]
    have hh := mul_le_mul hb ht (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hh' := mul_le_mul hh hz2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 1)
    norm_num only [mul_one] at hh'
    exact hh' 
  have hr := remainder_bound p hK x hx
  have hn10 : 10 / (p.N : ℝ) ≤ 10 := (div_le_iff₀ hn0).2 (by nlinarith only [hn])
  exact (abs_add_le _ _).trans (by linarith only [hlead, hr, hn10])

public theorem result :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
    ∀ p : CurieWeiss.Physical.Parameters, K0 ≤ CurieWeiss.Physical.K p →
      (∀ x : CurieWeiss.Physical.Coordinate, |CurieWeiss.Hybrid.finiteResidual p x| ≤ C) ∧
      |CurieWeiss.Hybrid.finiteResidual p (CurieWeiss.Physical.wellCoordinate p) +
        CurieWeiss.Physical.beta p *
          CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)| ≤
        C / (p.N : ℝ) := by
  refine ⟨12, 1, by norm_num, le_rfl, ?_⟩
  intro p hK
  constructor
  · intro x
    change |residualRaw p x.val| ≤ 12
    rw [← integral_derivative p x.val x.property]
    have hsub : uIcc (0 : ℝ) x.val ⊆ Icc (-1 : ℝ) 1 :=
      uIcc_subset_Icc (by norm_num) x.property
    have hbound : |∫ y in (0 : ℝ)..x.val, derivativeRaw p y| ≤ 12 * |x.val| := by
      simpa only [Real.norm_eq_abs, sub_zero] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (f := derivativeRaw p) (a := (0 : ℝ)) (b := x.val) (C := (12 : ℝ))
          (fun y hy => by
            simpa only [Real.norm_eq_abs] using derivative_bound p hK y
              (hsub (uIoc_subset_uIcc hy))))
    exact hbound.trans (by nlinarith only [abs_le.mpr x.property])
  · exact (corrected_residual_bound p hK).trans
      (div_le_div_of_nonneg_right (by norm_num : (10 : ℝ) ≤ 12) (Nat.cast_nonneg _))

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.ResidualUniformBounds
