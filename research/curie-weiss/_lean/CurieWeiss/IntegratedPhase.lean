module

public import CurieWeiss.PotentialCalculus

/-!
Exact integrated finite-N cancellation identity, direct (18).

Intuition: the gauge removes the linear finite-size drift correction from
the phase. The surviving integral has the limiting barrier difference,
the negative q-weighted residual, and two explicit finite-size terms.
Strategy: prove continuity on the actual compact interval, apply FTC to
U-F, and split the integral only after establishing integrability of every
summand. No q is replaced by beta/N and no error term is discarded.

This identity alone does not prove the Green-sum / Green-integral comparison.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace CurieWeiss

noncomputable section

def limitingBarrierIntegrand (β x : ℝ) : ℝ :=
  -thermodynamicSlope β x - Real.tanh (-thermodynamicSlope β x)

def limitingBarrierDifference (β s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..s, limitingBarrierIntegrand β x

def phaseResidualIntegrand (β x : ℝ) : ℝ := localTanh β x * reducedSlope β x ^ 2

def phaseResidual (β s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, phaseResidualIntegrand β x

def finitePhaseIntegrand (N : ℕ) (β x : ℝ) : ℝ :=
  localTanh β x ^ 2 * reducedSlope β x * (1 - reducedSlope β x ^ 2) /
    (1 + finiteQ N β * localTanh β x * reducedSlope β x)

def finitePhaseIntegral (N : ℕ) (β s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..s, finitePhaseIntegrand N β x

theorem continuous_localTanh (β : ℝ) : Continuous (localTanh β) :=
  continuous_tanh_exact.comp (continuous_const.mul continuous_id)

theorem continuousOn_thermodynamicSlope (β : ℝ) :
    ContinuousOn (thermodynamicSlope β) (Ioo (-1 : ℝ) 1) := by
  intro x hx
  exact ((hasDerivAt_artanh_exact x hx).continuousAt.sub
    (continuous_const.mul continuous_id).continuousAt).continuousWithinAt

theorem continuousOn_reducedSlope (β : ℝ) :
    ContinuousOn (reducedSlope β) (Icc (-1 : ℝ) 1) := by
  apply (continuous_id.sub (continuous_localTanh β)).continuousOn.div
    (continuous_const.sub (continuous_id.mul (continuous_localTanh β))).continuousOn
  intro x hx
  exact (one_sub_mul_tanh_pos β x hx.1 hx.2).ne'

theorem integral_localTanh (β s : ℝ) (hβ : β ≠ 0) :
    (∫ x in (0 : ℝ)..s, localTanh β x) = Real.log (Real.cosh (β * s)) / β := by
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => Real.log (Real.cosh (β * y)) / β) (localTanh β x) x := by
    convert (hasDerivAt_log_cosh β x).div_const β using 1
    field_simp [hβ]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((continuous_localTanh β).intervalIntegrable 0 s)
  simpa using hi

theorem integrated_adjusted_phase (N : ℕ) (β s : ℝ) (hN : 0 < N) (hβ : β ≠ 0)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (N : ℝ) * (adjustedPotential N β (exactPotential N β) s - entropyPotential β s) =
      (N : ℝ) * limitingBarrierDifference β s -
        ((N : ℝ) * finiteQ N β) * phaseResidual β s +
        ((N : ℝ) * finiteQ N β - β) * Real.log (Real.cosh (β * s)) / β -
        ((N : ℝ) * finiteQ N β ^ 2) * finitePhaseIntegral N β s := by
  have hi : uIcc (0 : ℝ) s = Icc (0 : ℝ) s := uIcc_of_le hs0
  have hsub : Icc (0 : ℝ) s ⊆ Ioo (-1 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hs1⟩
  have hsub' : Icc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], le_trans hx.2 hs1.le⟩
  have ht := (continuous_localTanh β).continuousOn (s := Icc (0 : ℝ) s)
  have hz := (continuousOn_reducedSlope β).mono hsub'
  have hf := (continuousOn_thermodynamicSlope β).mono hsub
  have hden : ContinuousOn
      (fun x => 1 + finiteQ N β * localTanh β x * reducedSlope β x) (Icc (0 : ℝ) s) :=
    continuousOn_const.add ((continuousOn_const.mul ht).mul hz)
  have hr : ContinuousOn (finitePhaseIntegrand N β) (Icc (0 : ℝ) s) := by
    apply (((ht.pow 2).mul hz).mul (continuousOn_const.sub (hz.pow 2))).div hden
    intro x hx
    exact (reduced_denominator_pos N β x hN (hsub' hx).1 (hsub' hx).2).ne'
  have hB : ContinuousOn (phaseResidualIntegrand β) (Icc (0 : ℝ) s) := ht.mul (hz.pow 2)
  have hL : ContinuousOn (limitingBarrierIntegrand β) (Icc (0 : ℝ) s) :=
    hf.neg.sub (continuous_tanh_exact.comp_continuousOn hf.neg)
  have hLInt : IntervalIntegrable (limitingBarrierIntegrand β) volume 0 s :=
    hL.intervalIntegrable_of_Icc hs0
  have htInt : IntervalIntegrable (localTanh β) volume 0 s :=
    (continuous_localTanh β).intervalIntegrable 0 s
  have hBInt : IntervalIntegrable (phaseResidualIntegrand β) volume 0 s :=
    hB.intervalIntegrable_of_Icc hs0
  have hrInt : IntervalIntegrable (finitePhaseIntegrand N β) volume 0 s :=
    hr.intervalIntegrable_of_Icc hs0
  let S : ℝ → ℝ := fun x => limitingBarrierIntegrand β x +
    (finiteQ N β - β / (N : ℝ)) * localTanh β x -
    finiteQ N β * phaseResidualIntegrand β x - finiteQ N β ^ 2 * finitePhaseIntegrand N β x
  have hSInt : IntervalIntegrable S volume 0 s :=
    ((hLInt.add (htInt.const_mul _)).sub (hBInt.const_mul _)).sub (hrInt.const_mul _)
  have hS (x : ℝ) (hx : x ∈ Icc (0 : ℝ) s) :
      HasDerivAt (fun y => adjustedPotential N β (exactPotential N β) y - entropyPotential β y)
        (S x) x := by
    have heq : S x =
        (reducedSlope β x - thermodynamicSlope β x) +
          (finiteQ N β - β / (N : ℝ)) * localTanh β x -
          finiteQ N β * localTanh β x * reducedSlope β x ^ 2 -
          finiteQ N β ^ 2 * localTanh β x ^ 2 * reducedSlope β x *
            (1 - reducedSlope β x ^ 2) /
            (1 + finiteQ N β * localTanh β x * reducedSlope β x) := by
      dsimp [S, limitingBarrierIntegrand, phaseResidualIntegrand, finitePhaseIntegrand]
      rw [Real.tanh_neg, ← reducedSlope_eq_tanh β x (hsub hx)]
      ring
    rw [heq]
    exact hasDerivAt_adjusted_phase_difference N β x hN (hsub hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hS x (hi ▸ hx)) hSInt
  have hzero : adjustedPotential N β (exactPotential N β) 0 - entropyPotential β 0 = 0 := by
    simp [adjustedPotential, exactPotential_zero, entropyPotential_zero]
  rw [hzero, sub_zero] at hFTC
  have hsplit : (∫ x in (0 : ℝ)..s, S x) =
      limitingBarrierDifference β s + (finiteQ N β - β / (N : ℝ)) *
        (∫ x in (0 : ℝ)..s, localTanh β x) -
        finiteQ N β * phaseResidual β s - finiteQ N β ^ 2 * finitePhaseIntegral N β s := by
    dsimp [S]
    rw [intervalIntegral.integral_sub
        ((hLInt.add (htInt.const_mul _)).sub (hBInt.const_mul _)) (hrInt.const_mul _),
      intervalIntegral.integral_sub (hLInt.add (htInt.const_mul _)) (hBInt.const_mul _),
      intervalIntegral.integral_add hLInt (htInt.const_mul _)]
    simp only [intervalIntegral.integral_const_mul, limitingBarrierDifference,
      phaseResidual, finitePhaseIntegral]
  rw [← hFTC, hsplit, integral_localTanh β s hβ]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hNr, hβ]
  ring

end

end CurieWeiss
