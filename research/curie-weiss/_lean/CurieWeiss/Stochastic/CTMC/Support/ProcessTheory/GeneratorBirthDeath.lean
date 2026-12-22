module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.GeneratorAlgebra

/-! Exact physical birth-death generator, with literal boundary-zero terms. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped BigOperators
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem initial_generator_birth_death (p : Parameters) (i : State p) (f : State p → ℝ) :
    exitRate p i * ((∫ j : State p, f j ∂embeddedKernel p i)-f i) =
      (if h : i.val < p.N then upwardRate p.N i.val (beta p) *
        (f ⟨i.val+1, by omega⟩-f i) else 0) +
      (if h : 0 < i.val then downwardRate p.N i.val (beta p) *
        (f ⟨i.val-1, by have := i.isLt; omega⟩-f i) else 0) := by
  classical
  rw [initial_generator_exact_rate_sum]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hlt : i.val < p.N
    · let u : State p := ⟨i.val+1, by omega⟩
      rw [dif_pos hlt]
      calc
        _ = (if u.val=i.val+1 then upwardRate p.N i.val (beta p) else 0) * (f u-f i) := by
          apply Finset.sum_eq_single u
          · intro j hj hju
            have hn : j.val ≠ i.val+1 := by
              intro h
              apply hju
              apply Fin.ext
              exact h
            simp [hn]
          · simp
        _ = _ := by simp [u]
    · rw [dif_neg hlt]
      have hi : i.val = p.N := by have := i.isLt; omega
      simp [hi, upwardRate_at_N]
  · by_cases hpos : 0 < i.val
    · let d : State p := ⟨i.val-1, by have := i.isLt; omega⟩
      rw [dif_pos hpos]
      calc
        _ = (if i.val=d.val+1 then downwardRate p.N i.val (beta p) else 0) * (f d-f i) := by
          apply Finset.sum_eq_single d
          · intro j hj hjd
            have hn : i.val ≠ j.val+1 := by
              intro h
              apply hjd
              apply Fin.ext
              change j.val = i.val-1
              omega
            simp [hn]
          · simp
        _ = _ := by
          have he : i.val = d.val+1 := by dsimp [d]; omega
          rw [if_pos he]
    · rw [dif_neg hpos]
      have hi : i.val = 0 := by omega
      simp [hi, downwardRate_zero]

end
end CurieWeiss.Stochastic.CTMC
