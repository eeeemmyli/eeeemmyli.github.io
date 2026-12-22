module

import Mathlib.Analysis.Calculus.Taylor

/-! Target second-order Taylor control with genuine AMBIENT C2 on the
observed segment. Mere one-sided C2 on a closed segment would not justify
replacing endpoint derivWithin by the ambient derivative. No third derivative
or global C2 across an auxiliary cap is assumed. -/
set_option autoImplicit false
open Set
noncomputable section
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch

private theorem ambient_C2_taylor_point (F : ℝ → ℝ) (x y : ℝ) (hne : x≠y)
    (hF : ∀ r∈uIcc x y,ContDiffAt ℝ 2 F r) :
    ∃ q∈uIoo x y,F y-F x-deriv F x*(y-x)=
      deriv (deriv F) q*(y-x)^2/2 := by
  obtain ⟨q,hq,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    (show ContDiffOn ℝ (1+1) F (uIcc x y) from fun r hr => (hF r hr).contDiffWithinAt)
  have hd : derivWithin F (uIcc x y) x=deriv F x :=
    ((hF x left_mem_uIcc).differentiableAt (by norm_num)).derivWithin
      ((uniqueDiffOn_uIcc hne) x left_mem_uIcc)
  have hp : taylorWithinEval F 1 (uIcc x y) x y=F x+deriv F x*(y-x) := by
    rw [show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,
      iteratedDerivWithin_one,hd]
    norm_num
    ring
  have hi : iteratedDeriv (1+1) F q=deriv (deriv F) q := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  rw [hp,hi] at he
  norm_num at he
  refine ⟨q,hq,?_⟩
  linarith [he]

private theorem ambient_C2_taylor_oscillation_bound (F : ℝ → ℝ) (x y ε : ℝ)
    (hF : ∀ r∈uIcc x y,ContDiffAt ℝ 2 F r)
    (hosc : ∀ r∈uIoo x y,|deriv (deriv F) r-deriv (deriv F) x|≤ε) :
    |F y-F x-deriv F x*(y-x)-deriv (deriv F) x*(y-x)^2/2| ≤ ε*(y-x)^2/2 := by
  by_cases hxy : x=y
  · subst y
    simp only [sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,abs_zero,le_refl]
  · obtain ⟨q,hq,he⟩ := ambient_C2_taylor_point F x y hxy hF
    have hr : F y-F x-deriv F x*(y-x)-deriv (deriv F) x*(y-x)^2/2=
        (deriv (deriv F) q-deriv (deriv F) x)*(y-x)^2/2 := by
      rw [he]
      ring
    rw [hr,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (y-x)),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hosc q hq) (sq_nonneg _)) (by norm_num)

end CurieWeiss.Stochastic.ReflectedDiffusionResearch
end
