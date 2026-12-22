module

import all CurieWeiss.Stochastic.CTMC.Support.NumericWeights

   
                                                                         
                                                                         
                                                                               
  
set_option autoImplicit false
open scoped BigOperators
open Filter

namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem renewal_sum_lower_bound (p : Parameters)
    (y : ℕ → State p) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (n : ℕ) :
    (∑ j ∈ Finset.range n, e j) / (p.N : ℝ) ≤
      ∑ j ∈ Finset.range n, e j / exitRate p (y j) := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  exact div_le_div_of_nonneg_left (he j)
    (exitRate_pos_le p (y j)).1 (exitRate_pos_le p (y j)).2

private theorem renewal_sum_strictMono (p : Parameters)
    (y : ℕ → State p) (e : ℕ → ℝ) (he : ∀ j, 0 < e j) :
    StrictMono (fun n : ℕ => ∑ j ∈ Finset.range n, e j / exitRate p (y j)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (div_pos (he n) (exitRate_pos_le p (y n)).1)

private theorem renewal_sum_tendsto_atTop (p : Parameters)
    (y : ℕ → State p) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hdiv : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, e j) atTop atTop) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, e j / exitRate p (y j))
      atTop atTop := by
  have hN : (0 : ℝ) < (p.N : ℝ) := Nat.cast_pos.mpr p.N_pos
  apply tendsto_atTop_atTop.2
  intro B
  obtain ⟨a, ha⟩ := tendsto_atTop_atTop.1 hdiv (B * (p.N : ℝ))
  refine ⟨a, ?_⟩
  intro n hn
  exact le_trans ((le_div_iff₀ hN).2 (ha n hn))
    (renewal_sum_lower_bound p y e he n)

end
end CurieWeiss.Stochastic.CTMC
