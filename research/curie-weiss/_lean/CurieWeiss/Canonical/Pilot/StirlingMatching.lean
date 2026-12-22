module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.PotentialCalculus
public import CurieWeiss.BinomialRemainder

open Set

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
/-- Exact binomial Stirling algebra on a bare positive natural count.
No parity or Parameters hypothesis is used, so order N-1 is admissible. -/
theorem log_binomial_stirling_identity (N k : ℕ) (hN : 0 < N)
    (hkpos : 0 < k) (hkN : k < N) :
    let x : ℝ := CurieWeiss.magnetization N k
    Real.log (N.choose k : ℝ) =
      (N : ℝ) * Real.log 2 - (N : ℝ) * CurieWeiss.entropyPotential 0 x +
        (Real.log 2 - Real.log Real.pi - Real.log (N : ℝ)) / 2 -
        Real.log (1 - x ^ 2) / 2 + CurieWeiss.binomialLogRemainder N k := by
  intro x
  have hkn : k ≤ N := hkN.le
  have hlpos : 0 < N - k := Nat.sub_pos_of_lt hkN
  have hn : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let n : ℝ := (N : ℝ)
  let j : ℝ := (k : ℝ)
  let l : ℝ := ((N - k : ℕ) : ℝ)
  have hnn : n ≠ 0 := hn.ne'
  have hj : 0 < j := Nat.cast_pos.mpr hkpos
  have hl : 0 < l := Nat.cast_pos.mpr hlpos
  have hjn : j < n := Nat.cast_lt.mpr hkN
  have hgeom : x = 2 * j / n - 1 := rfl
  have hxp : 0 < 1 + x := by
    rw [hgeom]
    have H := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hj) hn
    linarith only [H]
  have hxm : 0 < 1 - x := by
    rw [hgeom]
    have H : 2 * j / n < 2 := (div_lt_iff₀ hn).2 (by linarith only [hjn])
    linarith only [H]
  have hjs : j = n * (1 + x) / 2 := by rw [hgeom]; field_simp [hnn] <;> ring
  have hls : l = n * (1 - x) / 2 := by
    dsimp only [l]
    rw [Nat.cast_sub hkn]
    change n - j = n * (1 - x) / 2
    rw [hgeom]
    field_simp [hnn] <;> ring
  have hlogj : Real.log j = Real.log n + Real.log (1 + x) - Real.log 2 := by
    rw [hjs, Real.log_div (mul_ne_zero hn.ne' hxp.ne') (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_mul hn.ne' hxp.ne']
  have hlogl : Real.log l = Real.log n + Real.log (1 - x) - Real.log 2 := by
    rw [hls, Real.log_div (mul_ne_zero hn.ne' hxm.ne') (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_mul hn.ne' hxm.ne']
  have hlograd : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
      Real.log_mul hxp.ne' hxm.ne']
  have hchoose : 0 < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hnfac : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hjfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlfac : 0 < ((N - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfactorial : (N.choose k : ℝ) * (k.factorial : ℝ) *
      ((N - k).factorial : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hlogprod := congrArg Real.log hfactorial
  rw [Real.log_mul (mul_ne_zero hchoose.ne' hjfac.ne') hlfac.ne',
    Real.log_mul hchoose.ne' hjfac.ne'] at hlogprod
  have hNs := CurieWeiss.log_factorial_stirling_remainder N hN
  have hjsr := CurieWeiss.log_factorial_stirling_remainder k hkpos
  have hlsr := CurieWeiss.log_factorial_stirling_remainder (N - k) hlpos
  change Real.log (N.factorial : ℝ) = (n + 1 / 2) * Real.log n - n +
    Real.log (2 * Real.pi) / 2 + CurieWeiss.stirlingLogRemainder N at hNs
  change Real.log (k.factorial : ℝ) = (j + 1 / 2) * Real.log j - j +
    Real.log (2 * Real.pi) / 2 + CurieWeiss.stirlingLogRemainder k at hjsr
  change Real.log ((N - k).factorial : ℝ) = (l + 1 / 2) * Real.log l - l +
    Real.log (2 * Real.pi) / 2 + CurieWeiss.stirlingLogRemainder (N - k) at hlsr
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero] at hNs hjsr hlsr
  rw [hlogj, hjs] at hjsr
  rw [hlogl, hls] at hlsr
  change Real.log (N.choose k : ℝ) =
    n * Real.log 2 - n * CurieWeiss.entropyPotential 0 x +
      (Real.log 2 - Real.log Real.pi - Real.log n) / 2 -
      Real.log (1 - x ^ 2) / 2 + CurieWeiss.binomialLogRemainder N k
  dsimp only [CurieWeiss.binomialLogRemainder, CurieWeiss.entropyPotential]
  nlinarith only [hlogprod, hNs, hjsr, hlsr, hlograd]

private theorem state_window_quartile_indices (p : Parameters) (k : State p)
    (hx : |position p k| ≤ 1 / 2) :
    0 < k.val ∧ k.val < p.N ∧ p.N ≤ 4 * k.val ∧ p.N ≤ 4 * (p.N - k.val) := by
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hkn : k.val ≤ p.N := Nat.le_of_lt_succ k.isLt
  have hx' : |2 * (k.val : ℝ) / (p.N : ℝ) - 1| ≤ 1 / 2 := hx
  have hlow : (1 / 2 : ℝ) ≤ 2 * (k.val : ℝ) / (p.N : ℝ) := by
    linarith only [(abs_le.mp hx').1]
  have hupp : 2 * (k.val : ℝ) / (p.N : ℝ) ≤ 3 / 2 := by
    linarith only [(abs_le.mp hx').2]
  have hlow' := (le_div_iff₀ hn).1 hlow
  have hupp' := (div_le_iff₀ hn).1 hupp
  have hquarterR : (p.N : ℝ) ≤ 4 * (k.val : ℝ) := by linarith only [hlow']
  have hquarterR' : (p.N : ℝ) ≤ 4 * ((p.N - k.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn]
    linarith only [hupp']
  have hkpos : 0 < k.val := by
    exact_mod_cast (show (0 : ℝ) < (k.val : ℝ) by linarith only [hquarterR, hn])
  have hkN : k.val < p.N := by
    exact_mod_cast (show (k.val : ℝ) < (p.N : ℝ) by linarith only [hupp', hn])
  exact ⟨hkpos, hkN, by exact_mod_cast hquarterR, by exact_mod_cast hquarterR'⟩

/-- The exact normalized actual state-weight ratio in source (6), with a
uniform relative Stirling error, including production of its factorial windows. -/
theorem state_stirling_matching :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters) (k : State p),
      |position p k| ≤ 1 / 2 →
      let D : ℝ := h p * (Real.sqrt (1 - position p k ^ 2))⁻¹ *
        Real.exp (-((p.N : ℝ) * CurieWeiss.entropyPotential (beta p) (position p k)))
      omega p k / D = Real.exp (CurieWeiss.binomialLogRemainder p.N k.val) ∧
      |omega p k / D - 1| ≤ C / (p.N : ℝ) := by
  refine ⟨2, by norm_num, ?_⟩
  intro p k hx D
  obtain ⟨hkpos, hkN, hquarter, hquarter'⟩ := state_window_quartile_indices p k hx
  have hkn : k.val ≤ p.N := hkN.le
  have hn : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  have hn1 : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast p.N_pos
  let n : ℝ := (p.N : ℝ)
  let x : ℝ := position p k
  let E : ℝ := CurieWeiss.binomialLogRemainder p.N k.val
  have hxabs : |x| ≤ 1 / 2 := hx
  have hxp : 0 < 1 + x := by linarith only [(abs_le.mp hxabs).1]
  have hxm : 0 < 1 - x := by linarith only [(abs_le.mp hxabs).2]
  have hrad : 0 < 1 - x ^ 2 := by nlinarith only [mul_pos hxp hxm]
  have hb : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hrad
  have hchoose : 0 < (p.N.choose k.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hlogchoose : Real.log (p.N.choose k.val : ℝ) =
      n * Real.log 2 - n * CurieWeiss.entropyPotential 0 x +
        (Real.log 2 - Real.log Real.pi - Real.log n) / 2 -
        Real.log (1 - x ^ 2) / 2 + E :=
    log_binomial_stirling_identity p.N k.val p.N_pos hkpos hkN
  have hh : 0 < h p := by unfold h; exact div_pos (by norm_num) hn
  have hcn : 0 < Cnormal p := by
    unfold Cnormal
    exact mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr
      (div_pos (by norm_num) (mul_pos Real.pi_pos hn)))
  have hsw : 0 < CurieWeiss.stateWeight p.N k.val (beta p) :=
    CurieWeiss.stateWeight_pos p.N k.val (beta p) hkn
  have how : 0 < omega p k := by
    unfold omega
    exact mul_pos (div_pos hh hcn) hsw
  have hD : 0 < D := by
    change 0 < h p * (Real.sqrt (1 - x ^ 2))⁻¹ *
      Real.exp (-(n * CurieWeiss.entropyPotential (beta p) x))
    exact mul_pos (mul_pos hh (inv_pos.mpr hb)) (Real.exp_pos _)
  have hlogcn : Real.log (Cnormal p) =
      n * Real.log 2 + (Real.log 2 - Real.log Real.pi - Real.log n) / 2 := by
    unfold Cnormal
    rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
        (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos Real.pi_pos hn))).ne',
      Real.log_pow, Real.log_sqrt (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hn.le)),
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero Real.pi_ne_zero hn.ne'),
      Real.log_mul Real.pi_ne_zero hn.ne']
    ring
  have hlogb : Real.log (Real.sqrt (1 - x ^ 2)) = Real.log (1 - x ^ 2) / 2 :=
    Real.log_sqrt hrad.le
  have hlogomega : Real.log (omega p k) = Real.log (h p) - Real.log (Cnormal p) +
      Real.log (p.N.choose k.val : ℝ) + (beta p) * n * x ^ 2 / 2 := by
    change Real.log ((h p / Cnormal p) *
      ((p.N.choose k.val : ℝ) * Real.exp ((beta p) * n * x ^ 2 / 2))) = _
    rw [Real.log_mul (div_ne_zero hh.ne' hcn.ne') (mul_ne_zero hchoose.ne' (Real.exp_ne_zero _)),
      Real.log_div hh.ne' hcn.ne', Real.log_mul hchoose.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hlogD : Real.log D = Real.log (h p) - Real.log (Real.sqrt (1 - x ^ 2)) -
      n * CurieWeiss.entropyPotential (beta p) x := by
    change Real.log (h p * (Real.sqrt (1 - x ^ 2))⁻¹ *
      Real.exp (-(n * CurieWeiss.entropyPotential (beta p) x))) = _
    rw [Real.log_mul (mul_ne_zero hh.ne' (inv_ne_zero hb.ne')) (Real.exp_ne_zero _),
      Real.log_mul hh.ne' (inv_ne_zero hb.ne'), Real.log_inv, Real.log_exp]
    ring
  have hlogratio : Real.log (omega p k / D) = E := by
    rw [Real.log_div how.ne' hD.ne', hlogomega, hlogD, hlogcn, hlogb, hlogchoose]
    dsimp only [CurieWeiss.entropyPotential]
    ring
  have hratio : omega p k / D = Real.exp E := by
    calc
      _ = Real.exp (Real.log (omega p k / D)) := (Real.exp_log (div_pos how hD)).symm
      _ = _ := congrArg Real.exp hlogratio
  refine ⟨hratio, ?_⟩
  have hE : |E| ≤ 1 / (p.N : ℝ) := CurieWeiss.binomialLogRemainder_bound p.N k.val
    p.N_pos hkpos hkN hquarter hquarter'
  have hE1 : |E| ≤ 1 := hE.trans ((div_le_one hn).2 hn1)
  rw [hratio]
  calc
    _ ≤ 2 * |E| := Real.abs_exp_sub_one_le hE1
    _ ≤ 2 * (1 / (p.N : ℝ)) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = 2 / (p.N : ℝ) := by ring
/-- The exact inverse-conductance Stirling ratio in direct (7). The order
N-1 binomial identity is used on bare naturals, without any parity change. -/
theorem edge_stirling_exact_ratio (p : Parameters) (k : Edge p)
    (hz : |CurieWeiss.edgeMidpoint p.N k.val| ≤ 1 / 4) :
    let z : ℝ := CurieWeiss.edgeMidpoint p.N k.val
    let v : ℝ := 1 - 1 / (p.N : ℝ)
    let u : ℝ := z / v
    rho p k / ((p.N : ℝ) * h p * Real.cosh (beta p * z) *
      Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (beta p) z)) =
      Real.sqrt (v * (1 - u ^ 2)) *
        Real.exp (((p.N - 1 : ℕ) : ℝ) * CurieWeiss.entropyPotential 0 u -
          (p.N : ℝ) * CurieWeiss.entropyPotential 0 z -
          beta p / (2 * (p.N : ℝ)) -
          CurieWeiss.binomialLogRemainder (p.N - 1) k.val) := by
  intro z v u
  let n : ℝ := (p.N : ℝ)
  let m : ℝ := ((p.N - 1 : ℕ) : ℝ)
  let j : ℝ := (k.val : ℝ)
  let E : ℝ := CurieWeiss.binomialLogRemainder (p.N - 1) k.val
  let D : ℝ := n * h p * Real.cosh (beta p * z) *
    Real.exp (n * CurieWeiss.entropyPotential (beta p) z)
  have hN2 : 2 ≤ p.N := Nat.le_of_dvd p.N_pos p.N_even.two_dvd
  have hN1 : 1 ≤ p.N := (by norm_num : 1 ≤ 2).trans hN2
  have hn : 0 < n := Nat.cast_pos.mpr p.N_pos
  have hn2 : (2 : ℝ) ≤ n := by
    change (2 : ℝ) ≤ (p.N : ℝ)
    exact_mod_cast hN2
  have hmn : m = n - 1 := by dsimp only [m, n]; rw [Nat.cast_sub hN1]; norm_num
  have hm : 0 < m := by rw [hmn]; linarith only [hn2]
  have hNm : 0 < p.N - 1 := Nat.cast_pos.mp hm
  have hvm : v = m / n := by
    dsimp only [v]
    rw [hmn]
    field_simp [hn.ne'] <;> ring
  have hvhalf : (1 / 2 : ℝ) ≤ v := by
    rw [hvm]
    apply (le_div_iff₀ hn).2
    rw [hmn]
    linarith only [hn2]
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hvhalf
  have hzgeom : z = (2 * j + 1) / n - 1 := by
    change 2 * j / n - 1 + 1 / n = (2 * j + 1) / n - 1
    ring
  have hzabs : |z| ≤ 1 / 4 := hz
  have hlo : (3 / 4 : ℝ) ≤ (2 * j + 1) / n := by
    linarith only [(abs_le.mp hzabs).1, hzgeom]
  have hup : (2 * j + 1) / n ≤ 5 / 4 := by
    linarith only [(abs_le.mp hzabs).2, hzgeom]
  have hlo' := (le_div_iff₀ hn).1 hlo
  have hup' := (div_le_iff₀ hn).1 hup
  have hkpos : 0 < k.val := by
    have H : (0 : ℝ) < j := by linarith only [hlo', hn2]
    dsimp only [j] at H
    exact_mod_cast H
  have hkm : k.val < p.N - 1 := by
    have H : j < m := by rw [hmn]; linarith only [hup', hn2]
    dsimp only [j, m] at H
    exact_mod_cast H
  have huk : CurieWeiss.magnetization (p.N - 1) k.val = u := by
    change 2 * j / m - 1 = z / v
    rw [hvm, hzgeom]
    field_simp [hn.ne', hm.ne'] <;> nlinarith only [hmn]
  have huabs : |u| ≤ 1 / 2 := by
    change |z / v| ≤ 1 / 2
    rw [abs_div, abs_of_pos hv]
    apply (div_le_iff₀ hv).2
    linarith only [hzabs, hvhalf]
  have hup0 : 0 < 1 + u := by linarith only [(abs_le.mp huabs).1]
  have hum0 : 0 < 1 - u := by linarith only [(abs_le.mp huabs).2]
  have hrad : 0 < 1 - u ^ 2 := by nlinarith only [mul_pos hup0 hum0]
  have hsqrt : 0 < Real.sqrt (v * (1 - u ^ 2)) := Real.sqrt_pos.mpr (mul_pos hv hrad)
  have hchoose : 0 < ((p.N - 1).choose k.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkm.le)
  have hchooseLog := log_binomial_stirling_identity (p.N - 1) k.val hNm hkpos hkm
  dsimp only at hchooseLog
  rw [huk] at hchooseLog
  change Real.log ((p.N - 1).choose k.val : ℝ) =
    m * Real.log 2 - m * CurieWeiss.entropyPotential 0 u +
      (Real.log 2 - Real.log Real.pi - Real.log m) / 2 -
      Real.log (1 - u ^ 2) / 2 + E at hchooseLog
  have hlogv : Real.log v = Real.log m - Real.log n := by
    rw [hvm, Real.log_div hm.ne' hn.ne']
  have hlogsqrt : Real.log (Real.sqrt (v * (1 - u ^ 2))) =
      (Real.log m - Real.log n + Real.log (1 - u ^ 2)) / 2 := by
    rw [Real.log_sqrt (mul_nonneg hv.le hrad.le), Real.log_mul hv.ne' hrad.ne', hlogv]
  have hh : 0 < h p := by unfold h; exact div_pos (by norm_num) hn
  have hcn : 0 < Cnormal p := by
    unfold Cnormal
    exact mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr
      (div_pos (by norm_num) (mul_pos Real.pi_pos hn)))
  have hc : 0 < CurieWeiss.edgeConductance p.N k.val (beta p) :=
    CurieWeiss.edgeConductance_pos p.N k.val (beta p) k.isLt
  have hH : 0 < Real.cosh (beta p * z) := Real.cosh_pos _
  have hrho : 0 < rho p k := by
    unfold rho
    exact mul_pos (div_pos hcn hh)
      (CurieWeiss.edgeResistance_pos p.N k.val (beta p) k.isLt)
  have hD : 0 < D := mul_pos (mul_pos (mul_pos hn hh) hH) (Real.exp_pos _)
  have hlogh : Real.log (h p) = Real.log 2 - Real.log n := by
    change Real.log (2 / n) = _
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hn.ne']
  have hlogcn : Real.log (Cnormal p) =
      n * Real.log 2 + (Real.log 2 - Real.log Real.pi - Real.log n) / 2 := by
    unfold Cnormal
    rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
        (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos Real.pi_pos hn))).ne',
      Real.log_pow, Real.log_sqrt (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hn.le)),
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero Real.pi_ne_zero hn.ne'),
      Real.log_mul Real.pi_ne_zero hn.ne']
    ring
  have hlogc : Real.log (CurieWeiss.edgeConductance p.N k.val (beta p)) =
      Real.log n - Real.log 2 + Real.log ((p.N - 1).choose k.val : ℝ) +
        beta p * n * z ^ 2 / 2 + beta p / (2 * n) - Real.log (Real.cosh (beta p * z)) := by
    rw [CurieWeiss.midpoint_conductance_formula p.N k.val (beta p) k.isLt]
    change Real.log ((n / 2) * ((p.N - 1).choose k.val : ℝ) *
      Real.exp (beta p * n * z ^ 2 / 2 + beta p / (2 * n)) /
      Real.cosh (beta p * z)) = _
    rw [Real.log_div (mul_ne_zero (mul_ne_zero
        (div_ne_zero hn.ne' (by norm_num : (2 : ℝ) ≠ 0)) hchoose.ne') (Real.exp_ne_zero _)) hH.ne',
      Real.log_mul (mul_ne_zero (div_ne_zero hn.ne' (by norm_num : (2 : ℝ) ≠ 0)) hchoose.ne')
        (Real.exp_ne_zero _),
      Real.log_mul (div_ne_zero hn.ne' (by norm_num : (2 : ℝ) ≠ 0)) hchoose.ne',
      Real.log_div hn.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
    ring
  have hlogrho : Real.log (rho p k) = Real.log (Cnormal p) - Real.log (h p) -
      Real.log (CurieWeiss.edgeConductance p.N k.val (beta p)) := by
    change Real.log ((Cnormal p / h p) * (CurieWeiss.edgeConductance p.N k.val (beta p))⁻¹) = _
    rw [Real.log_mul (div_ne_zero hcn.ne' hh.ne') (inv_ne_zero hc.ne'),
      Real.log_div hcn.ne' hh.ne', Real.log_inv]
    ring
  have hlogD : Real.log D = Real.log n + Real.log (h p) +
      Real.log (Real.cosh (beta p * z)) + n * CurieWeiss.entropyPotential (beta p) z := by
    change Real.log (n * h p * Real.cosh (beta p * z) *
      Real.exp (n * CurieWeiss.entropyPotential (beta p) z)) = _
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hn.ne' hh.ne') hH.ne') (Real.exp_ne_zero _),
      Real.log_mul (mul_ne_zero hn.ne' hh.ne') hH.ne',
      Real.log_mul hn.ne' hh.ne', Real.log_exp]
  have hlogratio : Real.log (rho p k / D) =
      Real.log (Real.sqrt (v * (1 - u ^ 2))) +
        (m * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z -
          beta p / (2 * n) - E) := by
    rw [Real.log_div hrho.ne' hD.ne', hlogrho, hlogD, hlogc, hlogh,
      hlogcn, hchooseLog, hlogsqrt, hmn]
    dsimp only [CurieWeiss.entropyPotential]
    ring
  change rho p k / D = Real.sqrt (v * (1 - u ^ 2)) *
    Real.exp (m * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z -
      beta p / (2 * n) - E)
  calc
    _ = Real.exp (Real.log (rho p k / D)) := (Real.exp_log (div_pos hrho hD)).symm
    _ = Real.exp (Real.log (Real.sqrt (v * (1 - u ^ 2))) +
        (m * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z -
          beta p / (2 * n) - E)) := congrArg Real.exp hlogratio
    _ = _ := by rw [Real.exp_add, Real.exp_log hsqrt]

private theorem entropy_zero_sub_mul_artanh (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    CurieWeiss.entropyPotential 0 y - y * Real.artanh y = Real.log (1 - y ^ 2) / 2 := by
  have hp : 0 < 1 + y := by linarith only [hy.1]
  have hm : 0 < 1 - y := by linarith only [hy.2]
  rw [CurieWeiss.artanh_eq_log_difference y hy,
    show 1 - y ^ 2 = (1 + y) * (1 - y) by ring, Real.log_mul hp.ne' hm.ne']
  dsimp only [CurieWeiss.entropyPotential]
  ring

private theorem hasDerivAt_scaled_entropy (z r : ℝ) (hr : 0 < r)
    (hy : z / r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => s * CurieWeiss.entropyPotential 0 (z / s))
      (Real.log (1 - (z / r) ^ 2) / 2) r := by
  have hq : HasDerivAt (fun s : ℝ => z / s) (-z / r ^ 2) r := by
    simpa only [zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const r z).fun_div (hasDerivAt_id' r) hr.ne'
  have hI : HasDerivAt (CurieWeiss.entropyPotential 0) (Real.artanh (z / r)) (z / r) := by
    simpa only [CurieWeiss.thermodynamicSlope, zero_mul, sub_zero] using
      CurieWeiss.hasDerivAt_entropyPotential 0 (z / r) hy
  have hcoef : CurieWeiss.entropyPotential 0 (z / r) +
      r * (Real.artanh (z / r) * (-z / r ^ 2)) = Real.log (1 - (z / r) ^ 2) / 2 := by
    calc
      _ = CurieWeiss.entropyPotential 0 (z / r) - (z / r) * Real.artanh (z / r) := by
        field_simp [hr.ne'] <;> ring
      _ = _ := entropy_zero_sub_mul_artanh (z / r) hy
  have hcomp : HasDerivAt (fun s : ℝ => CurieWeiss.entropyPotential 0 (z / s))
      (Real.artanh (z / r) * (-z / r ^ 2)) r := by
    simpa only [Function.comp_def] using hI.comp r hq
  have hprod : HasDerivAt (fun s : ℝ => s * CurieWeiss.entropyPotential 0 (z / s))
      (CurieWeiss.entropyPotential 0 (z / r) +
        r * (Real.artanh (z / r) * (-z / r ^ 2))) r := by
    simpa only [one_mul] using (hasDerivAt_id' r).fun_mul hcomp
  simpa only [hcoef] using hprod

/-- The exact entropy/square-root amplitude cancellation at the actual
one-spin change of count. This real scalar form has no parity restriction. -/
theorem edge_entropy_amplitude_log_cancellation (n z : ℝ) (hn2 : 2 ≤ n)
    (hz : |z| ≤ 1 / 4) :
    let v : ℝ := 1 - 1 / n
    let u : ℝ := z / v
    |Real.log (Real.sqrt (v * (1 - u ^ 2))) +
      (n - 1) * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z| ≤
      2 / n := by
  intro v u
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hn2
  have heps : 0 < 1 / n := one_div_pos.mpr hn
  have hepshalf : 1 / n ≤ 1 / 2 := (div_le_iff₀ hn).2 (by linarith only [hn2])
  have hvhalf : (1 / 2 : ℝ) ≤ v := by dsimp only [v]; linarith only [hepshalf]
  have hvone : v ≤ 1 := by dsimp only [v]; linarith only [heps]
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hvhalf
  have hnv : n * v = n - 1 := by dsimp only [v]; field_simp [hn.ne'] <;> ring
  have hnvone : n * (1 - v) = 1 := by nlinarith only [hnv]
  have huabs : |u| ≤ 1 / 2 := by
    change |z / v| ≤ 1 / 2
    rw [abs_div, abs_of_pos hv]
    apply (div_le_iff₀ hv).2
    linarith only [hz, hvhalf]
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have H := (sq_le_sq₀ (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 huabs
    rw [sq_abs] at H
    nlinarith only [H]
  have hradU : 0 < 1 - u ^ 2 := by linarith only [hu2]
  have hz2 : z ^ 2 ≤ 1 / 16 := by
    have H := (sq_le_sq₀ (abs_nonneg z) (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 hz
    rw [sq_abs] at H
    nlinarith only [H]
  have hradZ : 0 < 1 - z ^ 2 := by linarith only [hz2]
  let H : ℝ → ℝ := fun r => r * CurieWeiss.entropyPotential 0 (z / r)
  let D : ℝ → ℝ := fun r => Real.log (1 - (z / r) ^ 2) / 2
  have hdivabs (r : ℝ) (hr : r ∈ Icc v 1) : |z / r| ≤ 1 / 2 := by
    have hrpos : 0 < r := hv.trans_le hr.1
    rw [abs_div, abs_of_pos hrpos]
    apply (div_le_iff₀ hrpos).2
    linarith only [hz, hvhalf, hr.1]
  have hdivmem (r : ℝ) (hr : r ∈ Icc v 1) : z / r ∈ Ioo (-1 : ℝ) 1 := by
    have Hb := abs_le.mp (hdivabs r hr)
    constructor <;> linarith only [Hb.1, Hb.2]
  have hder (r : ℝ) (hr : r ∈ Icc v 1) : HasDerivAt H (D r) r :=
    hasDerivAt_scaled_entropy z r (hv.trans_le hr.1) (hdivmem r hr)
  have hDbounds (r : ℝ) (hr : r ∈ Icc v 1) : D v ≤ D r ∧ D r ≤ D 1 := by
    have hrpos : 0 < r := hv.trans_le hr.1
    have hsmall : |z / r| ≤ |z / v| := by
      rw [abs_div, abs_div, abs_of_pos hrpos, abs_of_pos hv]
      apply (div_le_div_iff₀ hrpos hv).2
      exact mul_le_mul_of_nonneg_left hr.1 (abs_nonneg z)
    have hlarge : |z| ≤ |z / r| := by
      rw [abs_div, abs_of_pos hrpos]
      apply (le_div_iff₀ hrpos).2
      exact mul_le_of_le_one_right (abs_nonneg z) hr.2
    have hsmall2 := pow_le_pow_left₀ (abs_nonneg (z / r)) hsmall 2
    have hlarge2 := pow_le_pow_left₀ (abs_nonneg z) hlarge 2
    rw [sq_abs, sq_abs] at hsmall2 hlarge2
    have hradR : 0 < 1 - (z / r) ^ 2 :=
      lt_of_lt_of_le hradU (by change 1 - (z / v) ^ 2 ≤ _; linarith only [hsmall2])
    constructor
    · dsimp only [D]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hradU (by linarith only [hsmall2])) (by norm_num)
    · dsimp only [D]
      simp only [div_one]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hradR (by linarith only [hlarge2])) (by norm_num)
  have hlowder (r : ℝ) (hr : r ∈ Icc v 1) :
      HasDerivAt (fun s => H s - D v * s) (D r - D v) r := by
    convert (hder r hr).sub ((hasDerivAt_id r).const_mul (D v)) using 1 <;>
      first | rfl | ring
  have hhighder (r : ℝ) (hr : r ∈ Icc v 1) :
      HasDerivAt (fun s => H s - D 1 * s) (D r - D 1) r := by
    convert (hder r hr).sub ((hasDerivAt_id r).const_mul (D 1)) using 1 <;>
      first | rfl | ring
  have hlowmono : MonotoneOn (fun r => H r - D v * r) (Icc v 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc v 1)
      (fun r hr => (hlowder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hlowder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(hlowder r (interior_subset hr)).deriv]
    exact sub_nonneg.mpr (hDbounds r (interior_subset hr)).1
  have hhighmono : AntitoneOn (fun r => H r - D 1 * r) (Icc v 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc v 1)
      (fun r hr => (hhighder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hhighder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(hhighder r (interior_subset hr)).deriv]
    exact sub_nonpos.mpr (hDbounds r (interior_subset hr)).2
  have hlow := hlowmono ⟨le_rfl, hvone⟩ ⟨hvone, le_rfl⟩ hvone
  have hhigh := hhighmono ⟨le_rfl, hvone⟩ ⟨hvone, le_rfl⟩ hvone
  have hlowN := mul_le_mul_of_nonneg_left hlow hn.le
  have hhighN := mul_le_mul_of_nonneg_left hhigh hn.le
  have hlogvUpper : Real.log v ≤ 0 := by
    have Hl := Real.log_le_sub_one_of_pos hv
    linarith only [Hl, hvone]
  have hlogvLower : -(2 / n) ≤ Real.log v := by
    have Hl := Real.one_sub_inv_le_log_of_pos hv
    have hquot : (1 - v) / v ≤ 2 / n := by
      apply (div_le_iff₀ hv).2
      calc
        1 - v = (2 / n) * (1 / 2) := by dsimp only [v]; ring
        _ ≤ (2 / n) * v := mul_le_mul_of_nonneg_left hvhalf (by positivity)
    have he : 1 - v⁻¹ = -((1 - v) / v) := by field_simp [hv.ne'] <;> ring
    rw [he] at Hl
    linarith only [Hl, hquot]
  have huv : u * v = z := div_mul_cancel₀ z hv.ne'
  have hv2 : v ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg hv.le (sub_nonneg.mpr hvone)]
  have hgap : u ^ 2 - z ^ 2 ≤ 1 / (2 * n) := by
    have hfac : 1 - v ^ 2 ≤ 2 * (1 - v) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hvone) (sub_nonneg.mpr hvone)]
    have Hm := mul_le_mul hu2 hfac (sub_nonneg.mpr hv2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hzsq := congrArg (fun y : ℝ => y ^ 2) huv
    have Hgap : u ^ 2 - z ^ 2 ≤ (1 - v) / 2 := by nlinarith only [Hm, hzsq]
    calc
      _ ≤ (1 - v) / 2 := Hgap
      _ = 1 / (2 * n) := by dsimp only [v]; ring
  have hDgap : D 1 - D v ≤ 1 / n := by
    have Hl := Real.log_le_sub_one_of_pos (div_pos hradZ hradU)
    rw [Real.log_div hradZ.ne' hradU.ne'] at Hl
    have hfrac : (1 - z ^ 2) / (1 - u ^ 2) - 1 ≤ 2 / n := by
      apply (sub_le_iff_le_add).2
      apply (div_le_iff₀ hradU).2
      have Hrecip : 1 / (2 * n) ≤ (2 / n) * (1 - u ^ 2) := by
        calc
          _ = (2 / n) * (1 / 4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (show (1 / 4 : ℝ) ≤ 1 - u ^ 2 by linarith only [hu2]) (by positivity)
      calc
        1 - z ^ 2 = (1 - u ^ 2) + (u ^ 2 - z ^ 2) := by ring
        _ ≤ (1 - u ^ 2) + 1 / (2 * n) := add_le_add le_rfl hgap
        _ ≤ (1 - u ^ 2) + (2 / n) * (1 - u ^ 2) := add_le_add le_rfl Hrecip
        _ = (2 / n + 1) * (1 - u ^ 2) := by ring
    calc
      D 1 - D v = (Real.log (1 - z ^ 2) - Real.log (1 - u ^ 2)) / 2 := by
        dsimp only [D]
        simp only [div_one]
        change Real.log (1 - z ^ 2) / 2 - Real.log (1 - u ^ 2) / 2 =
          (Real.log (1 - z ^ 2) - Real.log (1 - u ^ 2)) / 2
        ring
      _ ≤ (2 / n) / 2 := div_le_div_of_nonneg_right (Hl.trans hfrac) (by norm_num)
      _ = 1 / n := by ring
  have hlogsqrt : Real.log (Real.sqrt (v * (1 - u ^ 2))) = Real.log v / 2 + D v := by
    rw [Real.log_sqrt (mul_nonneg hv.le hradU.le), Real.log_mul hv.ne' hradU.ne']
    change (Real.log v + Real.log (1 - u ^ 2)) / 2 =
      Real.log v / 2 + Real.log (1 - u ^ 2) / 2
    ring
  have hHv : n * H v = (n - 1) * CurieWeiss.entropyPotential 0 u := by
    dsimp only [H]
    rw [← mul_assoc, hnv]
  have hHone : H 1 = CurieWeiss.entropyPotential 0 z := by simp only [H, div_one, one_mul]
  have hDrelLow : n * (H 1 - H v) ≥ D v := by
    have Hm := congrArg (fun y : ℝ => y * D v) hnvone
    nlinarith only [hlowN, Hm]
  have hDrelHigh : n * (H 1 - H v) ≤ D 1 := by
    have Hm := congrArg (fun y : ℝ => y * D 1) hnvone
    nlinarith only [hhighN, Hm]
  rw [hlogsqrt, ← hHv, ← hHone]
  apply abs_le.mpr
  simp only [div_eq_mul_inv, one_mul] at hlogvLower hDgap heps ⊢
  constructor
  · nlinarith only [hlogvLower, hDgap, hDrelHigh]
  · nlinarith only [hlogvUpper, hDrelLow, heps]

private theorem stirling_exp_difference_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hordered (u v : ℝ) (hvu : v ≤ u) :
      |Real.exp u - Real.exp v| ≤ |u - v| * (Real.exp u + Real.exp v) := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v - u)) (Real.exp_pos u).le
    have he : Real.exp (v - u) * Real.exp u = Real.exp v := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at H
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hp : 0 ≤ (u - v) * Real.exp v :=
      mul_nonneg (sub_nonneg.mpr hvu) (Real.exp_pos v).le
    nlinarith only [H, hp]
  rcases le_total b a with h | h
  · exact hordered a b h
  · calc
      _ = |Real.exp b - Real.exp a| := abs_sub_comm _ _
      _ ≤ |b - a| * (Real.exp b + Real.exp a) := hordered b a h
      _ = _ := by rw [abs_sub_comm, add_comm]

/-- Actual edge resistance matching in direct (7), including all original
finite sizes and the exact midpoint correction; no extra barrier regime. -/
theorem edge_stirling_matching :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters) (k : Edge p),
      |CurieWeiss.edgeMidpoint p.N k.val| ≤ 1 / 4 →
      let z : ℝ := CurieWeiss.edgeMidpoint p.N k.val
      let D : ℝ := (p.N : ℝ) * h p * Real.cosh (beta p * z) *
        Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (beta p) z)
      |rho p k / D - 1| ≤ C / (p.N : ℝ) := by
  refine ⟨5 * (Real.exp 5 + 1), by positivity, ?_⟩
  intro p k hz z D
  let n : ℝ := (p.N : ℝ)
  let m : ℝ := ((p.N - 1 : ℕ) : ℝ)
  let j : ℝ := (k.val : ℝ)
  let v : ℝ := 1 - 1 / n
  let u : ℝ := z / v
  let E : ℝ := CurieWeiss.binomialLogRemainder (p.N - 1) k.val
  let B : ℝ := Real.log (Real.sqrt (v * (1 - u ^ 2))) +
    m * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z
  let T : ℝ := B - beta p / (2 * n) - E
  let R : ℝ := rho p k / D
  have hN2 : 2 ≤ p.N := Nat.le_of_dvd p.N_pos p.N_even.two_dvd
  have hN1 : 1 ≤ p.N := (by norm_num : 1 ≤ 2).trans hN2
  have hn : 0 < n := Nat.cast_pos.mpr p.N_pos
  have hn2 : (2 : ℝ) ≤ n := by
    change (2 : ℝ) ≤ (p.N : ℝ)
    exact_mod_cast hN2
  have hn1 : (1 : ℝ) ≤ n := (by norm_num : (1 : ℝ) ≤ 2).trans hn2
  have hmn : m = n - 1 := by dsimp only [m, n]; rw [Nat.cast_sub hN1]; norm_num
  have hm : 0 < m := by rw [hmn]; linarith only [hn2]
  have hNm : 0 < p.N - 1 := Nat.cast_pos.mp hm
  have hvhalf : (1 / 2 : ℝ) ≤ v := by
    dsimp only [v]
    have Heps : 1 / n ≤ 1 / 2 := (div_le_iff₀ hn).2 (by linarith only [hn2])
    linarith only [Heps]
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hvhalf
  have hzgeom : z = (2 * j + 1) / n - 1 := by
    change 2 * j / n - 1 + 1 / n = (2 * j + 1) / n - 1
    ring
  have hzabs : |z| ≤ 1 / 4 := hz
  have hlo : (3 / 4 : ℝ) ≤ (2 * j + 1) / n := by
    linarith only [(abs_le.mp hzabs).1, hzgeom]
  have hup : (2 * j + 1) / n ≤ 5 / 4 := by
    linarith only [(abs_le.mp hzabs).2, hzgeom]
  have hlo' := (le_div_iff₀ hn).1 hlo
  have hup' := (div_le_iff₀ hn).1 hup
  have hkpos : 0 < k.val := by
    have H : (0 : ℝ) < j := by linarith only [hlo', hn2]
    change (0 : ℝ) < (k.val : ℝ) at H
    exact_mod_cast H
  have hkm : k.val < p.N - 1 := by
    have H : j < m := by rw [hmn]; linarith only [hup', hn2]
    change (k.val : ℝ) < ((p.N - 1 : ℕ) : ℝ) at H
    exact_mod_cast H
  have hvm : v = m / n := by
    dsimp only [v]
    rw [hmn]
    field_simp [hn.ne'] <;> ring
  have hbare : CurieWeiss.magnetization (p.N - 1) k.val = u := by
    change 2 * j / m - 1 = z / v
    rw [hvm, hzgeom]
    field_simp [hn.ne', hm.ne'] <;> nlinarith only [hmn]
  have huabs : |u| ≤ 1 / 2 := by
    change |z / v| ≤ 1 / 2
    rw [abs_div, abs_of_pos hv]
    apply (div_le_iff₀ hv).2
    linarith only [hzabs, hvhalf]
  have huGeom : |2 * j / m - 1| ≤ 1 / 2 := by
    change |CurieWeiss.magnetization (p.N - 1) k.val| ≤ 1 / 2
    rw [hbare]
    exact huabs
  have hqlo : (1 / 2 : ℝ) ≤ 2 * j / m := by linarith only [(abs_le.mp huGeom).1]
  have hqhi : 2 * j / m ≤ 3 / 2 := by linarith only [(abs_le.mp huGeom).2]
  have hqlo' := (le_div_iff₀ hm).1 hqlo
  have hqhi' := (div_le_iff₀ hm).1 hqhi
  have hquarter : p.N - 1 ≤ 4 * k.val := by
    have H : m ≤ 4 * j := by linarith only [hqlo']
    change ((p.N - 1 : ℕ) : ℝ) ≤ 4 * (k.val : ℝ) at H
    exact_mod_cast H
  have hquarter' : p.N - 1 ≤ 4 * (p.N - 1 - k.val) := by
    have H : m ≤ 4 * (((p.N - 1 - k.val : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hkm.le]
      change m ≤ 4 * (m - j)
      linarith only [hqhi']
    change ((p.N - 1 : ℕ) : ℝ) ≤ 4 * ((p.N - 1 - k.val : ℕ) : ℝ) at H
    exact_mod_cast H
  have hEbare : |E| ≤ 1 / m := CurieWeiss.binomialLogRemainder_bound
    (p.N - 1) k.val hNm hkpos hkm hquarter hquarter'
  have hrecip : 1 / m ≤ 2 / n := by
    apply (div_le_div_iff₀ hm hn).2
    rw [hmn]
    linarith only [hn2]
  have hE : |E| ≤ 2 / n := hEbare.trans hrecip
  have hB : |B| ≤ 2 / n := by
    have H := edge_entropy_amplitude_log_cancellation n z hn2 hzabs
    change |Real.log (Real.sqrt (v * (1 - u ^ 2))) +
      (n - 1) * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z| ≤ 2 / n at H
    dsimp only [B]
    rw [hmn]
    exact H
  have hβ0 : 0 < beta p := by dsimp only [beta]; linarith only [p.delta_pos]
  have hβ2 : beta p ≤ 2 := by dsimp only [beta]; linarith only [p.delta_le]
  have hβterm : |beta p / (2 * n)| ≤ 1 / n := by
    rw [abs_of_pos (div_pos hβ0 (by positivity))]
    calc
      _ ≤ 2 / (2 * n) := div_le_div_of_nonneg_right hβ2 (by positivity)
      _ = _ := by ring
  have hT : |T| ≤ 5 / n := by
    calc
      _ ≤ |B - beta p / (2 * n)| + |E| := by
        simpa only [T, Real.norm_eq_abs] using norm_sub_le (B - beta p / (2 * n)) E
      _ ≤ (|B| + |beta p / (2 * n)|) + |E| := by
        apply add_le_add _ le_rfl
        simpa only [Real.norm_eq_abs] using norm_sub_le B (beta p / (2 * n))
      _ ≤ (2 / n + 1 / n) + 2 / n := add_le_add (add_le_add hB hβterm) hE
      _ = _ := by ring
  have hTfive : |T| ≤ 5 := hT.trans (div_le_self (by norm_num) hn1)
  have hEU : Real.exp T ≤ Real.exp 5 :=
    Real.exp_le_exp.mpr ((le_abs_self T).trans hTfive)
  have hradu : 0 < 1 - u ^ 2 := by
    have Hlo := (abs_le.mp huabs).1
    have Hhi := (abs_le.mp huabs).2
    have Hpos : 0 < (1 + u) * (1 - u) := mul_pos (by linarith only [Hlo]) (by linarith only [Hhi])
    nlinarith only [Hpos]
  have hsqrt : 0 < Real.sqrt (v * (1 - u ^ 2)) := Real.sqrt_pos.mpr (mul_pos hv hradu)
  have hexact := edge_stirling_exact_ratio p k hz
  change R = Real.sqrt (v * (1 - u ^ 2)) *
    Real.exp (m * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z -
      beta p / (2 * n) - E) at hexact
  have hRexp : R = Real.exp T := by
    have hTexact : T = Real.log (Real.sqrt (v * (1 - u ^ 2))) +
        (m * CurieWeiss.entropyPotential 0 u - n * CurieWeiss.entropyPotential 0 z -
          beta p / (2 * n) - E) := by dsimp only [T, B]; ring
    rw [hTexact, Real.exp_add, Real.exp_log hsqrt]
    exact hexact
  change |R - 1| ≤ (5 * (Real.exp 5 + 1)) / n
  rw [hRexp]
  calc
    _ ≤ |T| * (Real.exp T + 1) := by
      simpa only [Real.exp_zero, sub_zero] using stirling_exp_difference_le T 0
    _ ≤ (5 / n) * (Real.exp 5 + 1) :=
      mul_le_mul hT (add_le_add hEU le_rfl) (by positivity) (by positivity)
    _ = _ := by ring

/-- The actual binomial state weight has the endpoint-inclusive entropy bound.
This uses a single nonnegative binomial-probability term, without Stirling. -/
theorem actual_stateWeight_entropy_upper (N k : ℕ) (β : ℝ) (hk : k ≤ N) :
    CurieWeiss.stateWeight N k β ≤ (2 : ℝ) ^ N *
      Real.exp (-((N : ℝ) * CurieWeiss.entropyPotential β (CurieWeiss.magnetization N k))) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst N
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst k
    norm_num [CurieWeiss.stateWeight, CurieWeiss.magnetization]
  · let n : ℝ := N
    have hn : 0 < n := by dsimp only [n]; exact_mod_cast hN
    have htwo : (0 : ℝ) < 2 := by norm_num
    have h2pow : (2 : ℝ) ^ N = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log htwo]
    have hFminus : CurieWeiss.entropyPotential β (-1) = Real.log 2 - β / 2 := by
      norm_num [CurieWeiss.entropyPotential] <;> ring
    have hFplus : CurieWeiss.entropyPotential β 1 = Real.log 2 - β / 2 := by
      norm_num [CurieWeiss.entropyPotential] <;> ring
    by_cases hk0 : k = 0
    · subst k
      have hx : CurieWeiss.magnetization N 0 = -1 := by
        norm_num [CurieWeiss.magnetization]
      simp only [CurieWeiss.stateWeight, hx, Nat.choose_zero_right, Nat.cast_one,
        one_mul, neg_one_sq]
      rw [hFminus, h2pow]
      simp only [mul_one]
      change Real.exp (β * n / 2) ≤
        Real.exp (n * Real.log 2) * Real.exp (-(n * (Real.log 2 - β / 2)))
      apply le_of_eq
      rw [← Real.exp_add]
      congr 1
      ring
    · by_cases hkN : k = N
      · subst k
        have hx : CurieWeiss.magnetization N N = 1 := by
          dsimp only [CurieWeiss.magnetization]
          field_simp [hn.ne'] <;> ring
        simp only [CurieWeiss.stateWeight, hx, Nat.choose_self, Nat.cast_one,
          one_mul, one_pow]
        rw [hFplus, h2pow]
        simp only [mul_one]
        change Real.exp (β * n / 2) ≤
          Real.exp (n * Real.log 2) * Real.exp (-(n * (Real.log 2 - β / 2)))
        apply le_of_eq
        rw [← Real.exp_add]
        congr 1
        ring
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hklt : k < N := (lt_or_eq_of_le hk).resolve_right hkN
        let p : ℝ := (k : ℝ) / n
        let q : ℝ := 1 - p
        let x : ℝ := CurieWeiss.magnetization N k
        let S : ℝ := (k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log q
        have hkreal : (k : ℝ) < n := by dsimp only [n]; exact_mod_cast hklt
        have hp : 0 < p := div_pos (by exact_mod_cast hkpos) hn
        have hp1 : p < 1 := (div_lt_one hn).2 hkreal
        have hq : 0 < q := by dsimp only [q]; linarith only [hp1]
        have hpq : p + q = 1 := by dsimp only [q]; ring
        have hnp : n * p = (k : ℝ) := by
          dsimp only [p]
          field_simp [hn.ne'] <;> ring
        have hmk : ((N - k : ℕ) : ℝ) = n - (k : ℝ) := by
          rw [Nat.cast_sub hk]
        have hnq : n * q = ((N - k : ℕ) : ℝ) := by
          rw [hmk]
          dsimp only [q]
          nlinarith only [hnp]
        have hsum :
            (∑ j ∈ Finset.range (N + 1),
              p ^ j * q ^ (N - j) * (N.choose j : ℝ)) = 1 := by
          rw [← add_pow, hpq, one_pow]
        have hsingle : p ^ k * q ^ (N - k) * (N.choose k : ℝ) ≤
            ∑ j ∈ Finset.range (N + 1), p ^ j * q ^ (N - j) * (N.choose j : ℝ) := by
          apply Finset.single_le_sum (f := fun j : ℕ => p ^ j * q ^ (N - j) * (N.choose j : ℝ)) (a := k) (s := Finset.range (N + 1))
          · intro j _hj
            positivity
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hprob : p ^ k * q ^ (N - k) * (N.choose k : ℝ) ≤ 1 :=
          hsingle.trans_eq hsum
        have hpowp : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
          rw [Real.exp_nat_mul, Real.exp_log hp]
        have hpowq : q ^ (N - k) = Real.exp (((N - k : ℕ) : ℝ) * Real.log q) := by
          rw [Real.exp_nat_mul, Real.exp_log hq]
        have hpqpow : p ^ k * q ^ (N - k) = Real.exp S := by
          rw [hpowp, hpowq, ← Real.exp_add]
        have hprob' : (N.choose k : ℝ) * Real.exp S ≤ 1 := by
          calc
            _ = p ^ k * q ^ (N - k) * (N.choose k : ℝ) := by
              rw [← hpqpow]
              ring
            _ ≤ 1 := hprob
        have hchoose : (N.choose k : ℝ) ≤ Real.exp (-S) := by
          calc
            _ ≤ 1 / Real.exp S := (le_div_iff₀ (Real.exp_pos _)).2 hprob'
            _ = Real.exp (-S) := by rw [Real.exp_neg, one_div]
        have hxplus : 1 + x = 2 * p := by
          dsimp only [x, CurieWeiss.magnetization, p, n]
          ring
        have hxmin : 1 - x = 2 * q := by
          dsimp only [x, CurieWeiss.magnetization, q, p, n]
          ring
        have hF : n * CurieWeiss.entropyPotential β x =
            n * Real.log 2 + (k : ℝ) * Real.log p +
              ((N - k : ℕ) : ℝ) * Real.log q - β * n * x ^ 2 / 2 := by
          calc
            _ = n * Real.log 2 + (n * p) * Real.log p +
                (n * q) * Real.log q - β * n * x ^ 2 / 2 := by
              dsimp only [CurieWeiss.entropyPotential]
              rw [hxplus, hxmin, Real.log_mul htwo.ne' hp.ne', Real.log_mul htwo.ne' hq.ne']
              dsimp only [q]
              ring
            _ = _ := by rw [hnp, hnq]
        change (N.choose k : ℝ) * Real.exp (β * n * x ^ 2 / 2) ≤
          (2 : ℝ) ^ N * Real.exp (-(n * CurieWeiss.entropyPotential β x))
        calc
          _ ≤ Real.exp (-S) * Real.exp (β * n * x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hchoose (Real.exp_pos _).le
          _ = (2 : ℝ) ^ N * Real.exp (-(n * CurieWeiss.entropyPotential β x)) := by
            rw [h2pow, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [hF]
            dsimp only [S]
            ring

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
