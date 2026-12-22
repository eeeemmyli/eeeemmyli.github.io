module

public import CurieWeiss.FinitePhaseBounds

/-!
Quantitative cancellation in the actual finite-N adjusted phase.

Combines the exact integrated identity with explicit bounds on every
finite-N term. The result is unconditional about this analytic phase on
the original parameter domain. It is not the MFPT ratio theorem: direct
(17), comparing the actual Green quantities to the phase, remains open.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace CurieWeiss

noncomputable section

theorem adjusted_phase_residual_bound (N : ℕ) (δ s : ℝ) (hN : 0 < N)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) :
    |(N : ℝ) * (adjustedPotential N (1 + δ) (exactPotential N (1 + δ)) s -
        entropyPotential (1 + δ) s) - (N : ℝ) * limitingBarrierDifference (1 + δ) s| ≤
      4 * δ ^ 4 + 5 / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hβ : 0 < 1 + δ := by linarith
  obtain ⟨hq0, hNq0, hNqβ, hqgap, hq2⟩ := finiteQ_uniform_bounds N δ hN hδ hδ0
  obtain ⟨hB0, hB⟩ := phaseResidual_uniform_bound δ s hδ hδ0 hs hroot
  have hI := finitePhase_integral_bounded N δ s hN hδ hδ0 hs hroot
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hlog := log_cosh_quadratic_bounds ((1 + δ) * s) (mul_nonneg hβ.le hs.1.le)
  have hlogFactor : |Real.log (Real.cosh ((1 + δ) * s)) / (1 + δ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hlog.1 hβ.le)]
    apply (div_le_iff₀ hβ).2
    have hmul := mul_le_mul_of_nonneg_left hs2 (sq_nonneg (1 + δ))
    have hβ2 : (1 + δ) ^ 2 ≤ 2 * (1 + δ) := by nlinarith
    nlinarith only [hlog.2, hmul, hβ2]
  have hrecip : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hn) hn).2
    nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr hn1)]
  have hA : |((N : ℝ) * finiteQ N (1 + δ)) * phaseResidual (1 + δ) s| ≤ 4 * δ ^ 4 := by
    rw [abs_mul, abs_of_nonneg hNq0, abs_of_nonneg hB0]
    calc
      _ ≤ (1 + δ) * (3 * δ ^ 4) := mul_le_mul hNqβ hB hB0 hβ.le
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 4 / 3)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hδ.le 4))
        nlinarith only [h]
  have hC : |((N : ℝ) * finiteQ N (1 + δ) - (1 + δ)) *
      (Real.log (Real.cosh ((1 + δ) * s)) / (1 + δ))| ≤ 1 / (N : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (N : ℝ) ^ 2) * 1 := mul_le_mul hqgap hlogFactor (abs_nonneg _) (by positivity)
      _ = 1 / (N : ℝ) ^ 2 := mul_one _
      _ ≤ _ := hrecip
  have hE : |((N : ℝ) * finiteQ N (1 + δ) ^ 2) * finitePhaseIntegral N (1 + δ) s| ≤
      4 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hn.le (sq_nonneg _))]
    calc
      _ ≤ (2 / (N : ℝ)) * 2 := mul_le_mul hq2 hI (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have heq := integrated_adjusted_phase N (1 + δ) s hN hβ.ne' hs.1.le hs.2
  have hrearr : (N : ℝ) * (adjustedPotential N (1 + δ) (exactPotential N (1 + δ)) s -
      entropyPotential (1 + δ) s) - (N : ℝ) * limitingBarrierDifference (1 + δ) s =
      -(((N : ℝ) * finiteQ N (1 + δ)) * phaseResidual (1 + δ) s) +
        ((N : ℝ) * finiteQ N (1 + δ) - (1 + δ)) *
          (Real.log (Real.cosh ((1 + δ) * s)) / (1 + δ)) -
        ((N : ℝ) * finiteQ N (1 + δ) ^ 2) * finitePhaseIntegral N (1 + δ) s := by
    rw [heq]
    ring
  rw [hrearr]
  let A := ((N : ℝ) * finiteQ N (1 + δ)) * phaseResidual (1 + δ) s
  let C := ((N : ℝ) * finiteQ N (1 + δ) - (1 + δ)) *
    (Real.log (Real.cosh ((1 + δ) * s)) / (1 + δ))
  let E := ((N : ℝ) * finiteQ N (1 + δ) ^ 2) * finitePhaseIntegral N (1 + δ) s
  have ht : |-A + C - E| ≤ |A| + |C| + |E| := by
    calc
      _ = |(-A + C) + (-E)| := by ring_nf
      _ ≤ |-A + C| + |-E| := abs_add_le _ _
      _ ≤ (|-A| + |C|) + |-E| := add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by simp only [abs_neg]
  change |-A + C - E| ≤ _
  calc
    _ ≤ |A| + |C| + |E| := ht
    _ ≤ (4 * δ ^ 4 + 1 / (N : ℝ)) + 4 / (N : ℝ) := add_le_add (add_le_add hA hC) hE
    _ = _ := by ring

theorem adjusted_phase_uniform_leading (N : ℕ) (δ s : ℝ) (hN : 0 < N)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) (hs : s ∈ Ioo 0 1)
    (hroot : Real.artanh s = (1 + δ) * s) :
    |(N : ℝ) * (adjustedPotential N (1 + δ) (exactPotential N (1 + δ)) s -
        entropyPotential (1 + δ) s) - (3 / 40 : ℝ) * (N : ℝ) * δ ^ 5| ≤
      42 * (N : ℝ) * δ ^ 6 + 4 * δ ^ 4 + 5 / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp := adjusted_phase_residual_bound N δ s hN hδ hδ0 hs hroot
  have hD := limitingBarrier_uniform_leading δ s hδ hδ0 hs hroot
  have hDmul : |(N : ℝ) * limitingBarrierDifference (1 + δ) s -
      (3 / 40 : ℝ) * (N : ℝ) * δ ^ 5| ≤ 42 * (N : ℝ) * δ ^ 6 := by
    calc
      _ = |(N : ℝ) * (limitingBarrierDifference (1 + δ) s - (3 / 40 : ℝ) * δ ^ 5)| :=
        congrArg abs (by ring)
      _ = (N : ℝ) * |limitingBarrierDifference (1 + δ) s - (3 / 40 : ℝ) * δ ^ 5| := by
        rw [abs_mul, abs_of_pos hn]
      _ ≤ (N : ℝ) * (42 * δ ^ 6) := mul_le_mul_of_nonneg_left hD hn.le
      _ = _ := by ring
  have ht := abs_sub_le
    ((N : ℝ) * (adjustedPotential N (1 + δ) (exactPotential N (1 + δ)) s - entropyPotential (1 + δ) s))
    ((N : ℝ) * limitingBarrierDifference (1 + δ) s) ((3 / 40 : ℝ) * (N : ℝ) * δ ^ 5)
  linarith only [ht, hp, hDmul]

theorem adjusted_phase_positiveWell (N : ℕ) (δ : ℝ) (hN : 0 < N)
    (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    |(N : ℝ) * (adjustedPotential N (1 + δ) (exactPotential N (1 + δ)) (positiveWell δ) -
        entropyPotential (1 + δ) (positiveWell δ)) - (3 / 40 : ℝ) * (N : ℝ) * δ ^ 5| ≤
      42 * (N : ℝ) * δ ^ 6 + 4 * δ ^ 4 + 5 / (N : ℝ) := by
  obtain ⟨hs, hroot⟩ := positiveWell_spec δ hδ hδ0
  exact adjusted_phase_uniform_leading N δ (positiveWell δ) hN hδ hδ0 hs hroot

end

end CurieWeiss
