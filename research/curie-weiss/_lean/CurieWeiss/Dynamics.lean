module

public import CurieWeiss.Reflection

/-!
Exact finite-N heat-bath identities: R1-R2 and D2-D4.
The definitions below are algebraic rates and infinitesimal moment formulas.
They do not yet construct either stochastic process or identify an expected
hitting time with a deterministic Green formula.
-/

@[expose] public section

set_option autoImplicit false

namespace CurieWeiss

noncomputable section

def downwardRate (N k : ℕ) (β : ℝ) : ℝ :=
  (k : ℝ) / 2 * (1 - Real.tanh (β * (magnetization N k - 1 / (N : ℝ))))

def upwardExtension (N : ℕ) (β m : ℝ) : ℝ :=
  (N : ℝ) * (1 - m) / 4 * (1 + Real.tanh (β * (m + 1 / (N : ℝ))))

def downwardExtension (N : ℕ) (β m : ℝ) : ℝ :=
  (N : ℝ) * (1 + m) / 4 * (1 - Real.tanh (β * (m - 1 / (N : ℝ))))

def exactDrift (N : ℕ) (β m : ℝ) : ℝ :=
  (2 / (N : ℝ)) * (upwardExtension N β m - downwardExtension N β m)

def exactAmplitude (N : ℕ) (β m : ℝ) : ℝ :=
  (2 / (N : ℝ)) * (upwardExtension N β m + downwardExtension N β m)

def jumpInstantaneousVariance (N : ℕ) (β m : ℝ) : ℝ :=
  (2 / (N : ℝ)) ^ 2 * (upwardExtension N β m + downwardExtension N β m)

theorem upwardExtension_at_lattice (N k : ℕ) (β : ℝ) (hN : 0 < N) :
    upwardExtension N β (magnetization N k) = upwardRate N k β := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hfactor : (N : ℝ) * (1 - magnetization N k) / 4 =
      ((N : ℝ) - (k : ℝ)) / 2 := by
    unfold magnetization
    field_simp [hNr]
    ring
  unfold upwardExtension upwardRate edgeMidpoint
  rw [hfactor]

theorem downwardExtension_at_lattice (N k : ℕ) (β : ℝ) (hN : 0 < N) :
    downwardExtension N β (magnetization N k) = downwardRate N k β := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hfactor : (N : ℝ) * (1 + magnetization N k) / 4 = (k : ℝ) / 2 := by
    unfold magnetization
    field_simp [hNr]
    ring
  unfold downwardExtension downwardRate
  rw [hfactor]

theorem exactDrift_expansion (N : ℕ) (β m : ℝ) (hN : 0 < N) :
    exactDrift N β m = -m +
      ((1 - m) * Real.tanh (β * (m + 1 / (N : ℝ))) +
        (1 + m) * Real.tanh (β * (m - 1 / (N : ℝ)))) / 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold exactDrift upwardExtension downwardExtension
  field_simp [hNr]
  ring

theorem exactAmplitude_expansion (N : ℕ) (β m : ℝ) (hN : 0 < N) :
    exactAmplitude N β m =
      ((1 - m) * (1 + Real.tanh (β * (m + 1 / (N : ℝ)))) +
        (1 + m) * (1 - Real.tanh (β * (m - 1 / (N : ℝ))))) / 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold exactAmplitude upwardExtension downwardExtension
  field_simp [hNr]
  ring

theorem exact_variance_matching (N : ℕ) (β m : ℝ) :
    jumpInstantaneousVariance N β m = 2 * exactAmplitude N β m / (N : ℝ) := by
  unfold jumpInstantaneousVariance exactAmplitude
  ring

theorem upwardExtension_reflection (N : ℕ) (β m : ℝ) :
    upwardExtension N β (-m) = downwardExtension N β m := by
  unfold upwardExtension downwardExtension
  have h : β * (-m + 1 / (N : ℝ)) = -(β * (m - 1 / (N : ℝ))) := by ring
  rw [h, Real.tanh_neg]
  ring

theorem downwardExtension_reflection (N : ℕ) (β m : ℝ) :
    downwardExtension N β (-m) = upwardExtension N β m := by
  simpa using (upwardExtension_reflection N β (-m)).symm

theorem exactDrift_odd (N : ℕ) (β m : ℝ) :
    exactDrift N β (-m) = -exactDrift N β m := by
  unfold exactDrift
  rw [upwardExtension_reflection, downwardExtension_reflection]
  ring

theorem exactAmplitude_even (N : ℕ) (β m : ℝ) :
    exactAmplitude N β (-m) = exactAmplitude N β m := by
  unfold exactAmplitude
  rw [upwardExtension_reflection, downwardExtension_reflection]
  ring

theorem downwardRate_zero (N : ℕ) (β : ℝ) : downwardRate N 0 β = 0 := by
  simp [downwardRate]

theorem upwardRate_at_N (N : ℕ) (β : ℝ) : upwardRate N N β = 0 := by
  simp [upwardRate]

theorem upwardRate_pos (N k : ℕ) (β : ℝ) (hk : k < N) :
    0 < upwardRate N k β := by
  unfold upwardRate
  apply mul_pos
  · exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr hk)) (by norm_num)
  · linarith [Real.neg_one_lt_tanh (β * edgeMidpoint N k)]

theorem downwardRate_pos (N k : ℕ) (β : ℝ) (hk : 0 < k) :
    0 < downwardRate N k β := by
  unfold downwardRate
  apply mul_pos
  · exact div_pos (Nat.cast_pos.mpr hk) (by norm_num)
  · linarith [Real.tanh_lt_one (β * (magnetization N k - 1 / (N : ℝ)))]

theorem stateWeight_pos (N k : ℕ) (β : ℝ) (hk : k ≤ N) :
    0 < stateWeight N k β := by
  unfold stateWeight
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (Real.exp_pos _)

theorem edgeConductance_pos (N k : ℕ) (β : ℝ) (hk : k < N) :
    0 < edgeConductance N k β := by
  exact mul_pos (upwardRate_pos N k β hk) (stateWeight_pos N k β hk.le)

theorem edgeResistance_pos (N k : ℕ) (β : ℝ) (hk : k < N) :
    0 < edgeResistance N k β := by
  exact inv_pos.mpr (edgeConductance_pos N k β hk)

theorem stateWeight_reflection (N k : ℕ) (β : ℝ) (hN : 0 < N) (hk : k ≤ N) :
    stateWeight N (N - k) β = stateWeight N k β := by
  unfold stateWeight
  rw [Nat.choose_symm hk, magnetization_reflection N k hN hk, neg_sq]

theorem upwardRate_spin_reflection (N k : ℕ) (β : ℝ) (hN : 0 < N) (hk : k ≤ N) :
    upwardRate N (N - k) β = downwardRate N k β := by
  unfold upwardRate downwardRate edgeMidpoint
  rw [Nat.cast_sub hk, magnetization_reflection N k hN hk]
  have h : β * (-magnetization N k + 1 / (N : ℝ)) =
      -(β * (magnetization N k - 1 / (N : ℝ))) := by ring
  rw [h, Real.tanh_neg]
  ring

/-- Exact detailed balance R2. The proof uses the already established R7-R8. -/
theorem detailed_balance (N k : ℕ) (β : ℝ) (hk : k < N) :
    upwardRate N k β * stateWeight N k β =
      downwardRate N (k + 1) β * stateWeight N (k + 1) β := by
  have hN : 0 < N := by omega
  have hk' : k + 1 ≤ N := by omega
  have hi : N - 1 - k = N - (k + 1) := by omega
  change edgeConductance N k β = _
  rw [← edgeConductance_reflection N k β hk]
  unfold edgeConductance
  rw [hi, upwardRate_spin_reflection N (k + 1) β hN hk',
    stateWeight_reflection N (k + 1) β hN hk']

end

end CurieWeiss
