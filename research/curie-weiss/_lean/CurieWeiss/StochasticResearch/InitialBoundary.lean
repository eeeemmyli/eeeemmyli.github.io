module

import all CurieWeiss.Canonical.Pilot.NearestState
import all CurieWeiss.Comparison.Frozen.NormalizedGJRescaling

set_option autoImplicit false
open Set CurieWeiss.Physical

namespace CurieWeiss.StochasticResearch
noncomputable section

private theorem position_at_target (p : Parameters) (j : State p)
    (hj : j.val = b p) : position p j = 0 := by
  have hn : (0 : ℝ) < p.N := by exact_mod_cast p.N_pos
  have hb : (2 : ℝ) * (b p : ℝ) = (p.N : ℝ) := by
    exact_mod_cast two_mul_b p
  change 2 * (j.val : ℝ) / (p.N : ℝ) - 1 = 0
  rw [hj, hb, div_self hn.ne']
  norm_num

private theorem initial_le_target (p : Parameters) (i : Initial p) :
    i.val.val ≤ b p := by
  classical
  have hn : (0 : ℝ) < p.N := by exact_mod_cast p.N_pos
  have hbn : 2 * b p = p.N := two_mul_b p
  have hb : (2 : ℝ) * (b p : ℝ) = (p.N : ℝ) := by exact_mod_cast hbn
  let z : State p := ⟨b p, by omega⟩
  have hz : position p z = 0 := position_at_target p z rfl
  have hs : 0 < s p := (s_mem_Ioo p).1
  by_contra hbad
  have hib : b p < i.val.val := Nat.lt_of_not_ge hbad
  have hir : (b p : ℝ) < (i.val.val : ℝ) := by exact_mod_cast hib
  have hnum : (p.N : ℝ) < 2 * (i.val.val : ℝ) := by linarith
  have hdiv : 1 < 2 * (i.val.val : ℝ) / (p.N : ℝ) :=
    (lt_div_iff₀ hn).2 (by simpa using hnum)
  have hip : 0 < position p i.val := by
    change 0 < 2 * (i.val.val : ℝ) / (p.N : ℝ) - 1
    linarith
  have hmin := i.property z
  rw [hz, zero_add, abs_of_pos hs, abs_of_pos (add_pos hip hs)] at hmin
  linarith

private theorem jump_green_zero_at_initial_target (p : Parameters) (i : Initial p)
    (hi : i.val.val = b p) : GJ p i = 0 := by
  rw [normalized_GJ_rescaling, hi, CurieWeiss.jumpGreen_boundary]

private theorem diffusion_green_zero_at_initial_target (p : Parameters) (i : Initial p)
    (hi : i.val.val = b p) : GD p i = 0 := by
  have hx : position p i.val = 0 := position_at_target p i.val hi
  simp [GD, hx]

end
end CurieWeiss.StochasticResearch
