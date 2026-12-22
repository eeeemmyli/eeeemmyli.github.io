module

public import CurieWeiss.Canonical.Interface

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
theorem N_cast_pos (p : Parameters) : 0 < (p.N : ℝ) := by
  exact_mod_cast p.N_pos

theorem h_pos (p : Parameters) : 0 < h p := by
  unfold h
  exact div_pos (by norm_num) (N_cast_pos p)

theorem h_ne_zero (p : Parameters) : h p ≠ 0 :=
  ne_of_gt (h_pos p)

theorem Cnormal_pos (p : Parameters) : 0 < Cnormal p := by
  unfold Cnormal
  apply mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) p.N)
  exact Real.sqrt_pos.2
    (div_pos (by norm_num) (mul_pos Real.pi_pos (N_cast_pos p)))

theorem Cnormal_ne_zero (p : Parameters) : Cnormal p ≠ 0 :=
  ne_of_gt (Cnormal_pos p)

theorem normalized_speed_factor_pos (p : Parameters) : 0 < h p / Cnormal p :=
  div_pos (h_pos p) (Cnormal_pos p)

theorem normalized_scale_factor_pos (p : Parameters) : 0 < Cnormal p / h p :=
  div_pos (Cnormal_pos p) (h_pos p)

theorem normalized_speed_factor_ne_zero (p : Parameters) : h p / Cnormal p ≠ 0 :=
  ne_of_gt (normalized_speed_factor_pos p)

theorem normalized_scale_factor_ne_zero (p : Parameters) : Cnormal p / h p ≠ 0 :=
  ne_of_gt (normalized_scale_factor_pos p)

theorem normalization_mul_cancel (p : Parameters) :
    Cnormal p / h p * (h p / Cnormal p) = 1 := by
  rw [div_mul_div_cancel₀ (h_ne_zero p), div_self (Cnormal_ne_zero p)]

theorem normalization_mul_cancel_rev (p : Parameters) :
    h p / Cnormal p * (Cnormal p / h p) = 1 := by
  rw [div_mul_div_cancel₀ (Cnormal_ne_zero p), div_self (h_ne_zero p)]
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
