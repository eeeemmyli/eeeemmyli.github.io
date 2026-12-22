module

public import CurieWeiss.Model
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace CurieWeiss

/--
Reflection symmetry of the magnetization.

For N > 0 and 0 ≤ k ≤ N,

  m_N(N-k) = -m_N(k).
-/
theorem magnetization_reflection
    (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    magnetization N (N - k) =
      -magnetization N k := by
  unfold magnetization
  have hsub : ((N - k : ℕ) : ℝ) =
      (N : ℝ) - (k : ℝ) := by
    exact Nat.cast_sub hk
  rw [hsub]
  have hNreal : (N : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hNreal]
  ring

end CurieWeiss
