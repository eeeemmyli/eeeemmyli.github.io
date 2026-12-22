module

public import CurieWeiss.BirthDeathGreen

/-!
Exact accumulated-mass bookkeeping underlying AM9/AM12 and direct (16).

W excludes the target state b, while M_k includes state k. The error is
the positive weighted deficit, not a pointwise approximation. This module
proves the exact identity and signs. Uniform localization estimates are
separate obligations and are not assumed to have been established here.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace CurieWeiss

noncomputable section

def massBefore (w : ℕ → ℝ) (b : ℕ) : ℝ := ∑ j ∈ range b, w j

def weightedGreen (r w : ℕ → ℝ) (b i : ℕ) : ℝ :=
  ∑ k ∈ Ico i b, r k * prefixMass w k

def resistanceTotal (r : ℕ → ℝ) (b i : ℕ) : ℝ := ∑ k ∈ Ico i b, r k

theorem massBefore_sub_prefix (w : ℕ → ℝ) (b k : ℕ) (hk : k < b) :
    massBefore w b - prefixMass w k = ∑ j ∈ Ico (k + 1) b, w j := by
  have h := sum_range_add_sum_Ico w (show k + 1 ≤ b by omega)
  change prefixMass w k + (∑ j ∈ Ico (k + 1) b, w j) = massBefore w b at h
  linarith only [h]

theorem prefixMass_nonneg (w : ℕ → ℝ) (b k : ℕ) (hk : k < b)
    (hw : ∀ j, j < b → 0 ≤ w j) : 0 ≤ prefixMass w k := by
  apply sum_nonneg
  intro j hj
  apply hw j
  have hj' := mem_range.mp hj
  omega

theorem mass_deficit_bounds (w : ℕ → ℝ) (b k : ℕ) (hk : k < b)
    (hw : ∀ j, j < b → 0 ≤ w j) :
    0 ≤ massBefore w b - prefixMass w k ∧
      massBefore w b - prefixMass w k ≤ massBefore w b := by
  have hm := prefixMass_nonneg w b k hk hw
  constructor
  · rw [massBefore_sub_prefix w b k hk]
    apply sum_nonneg
    intro j hj
    exact hw j (mem_Ico.mp hj).2
  · linarith only [hm]

theorem weighted_mass_deficit_identity (r w : ℕ → ℝ) (b i : ℕ) :
    massBefore w b * resistanceTotal r b i - weightedGreen r w b i =
      ∑ k ∈ Ico i b, r k * (massBefore w b - prefixMass w k) := by
  unfold resistanceTotal weightedGreen
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul]
  ring

theorem weighted_mass_deficit_nonneg (r w : ℕ → ℝ) (b i : ℕ)
    (hr : ∀ k, k ∈ Ico i b → 0 ≤ r k) (hw : ∀ j, j < b → 0 ≤ w j) :
    0 ≤ massBefore w b * resistanceTotal r b i - weightedGreen r w b i := by
  rw [weighted_mass_deficit_identity]
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (hr k hk) (mass_deficit_bounds w b k (mem_Ico.mp hk).2 hw).1

theorem jumpGreen_weighted_deficit (N b i : ℕ) (β : ℝ) :
    massBefore (fun j => stateWeight N j β) b *
        resistanceTotal (fun k => edgeResistance N k β) b i - jumpGreen N b i β =
      ∑ k ∈ Ico i b, edgeResistance N k β *
        (massBefore (fun j => stateWeight N j β) b - prefixMass (fun j => stateWeight N j β) k) := by
  rw [jumpGreen_exact_sum]
  exact weighted_mass_deficit_identity _ _ b i

theorem jumpGreen_le_mass_product (N b i : ℕ) (β : ℝ) (hbN : b ≤ N) :
    jumpGreen N b i β ≤ massBefore (fun j => stateWeight N j β) b *
      resistanceTotal (fun k => edgeResistance N k β) b i := by
  have heq := jumpGreen_weighted_deficit N b i β
  have hsum : 0 ≤ ∑ k ∈ Ico i b, edgeResistance N k β *
      (massBefore (fun j => stateWeight N j β) b - prefixMass (fun j => stateWeight N j β) k) := by
    apply sum_nonneg
    intro k hk
    have hk' := mem_Ico.mp hk
    have hkr : 0 ≤ edgeResistance N k β := (edgeResistance_pos N k β (by omega)).le
    have hw : ∀ j, j < b → 0 ≤ stateWeight N j β :=
      fun j hj => (stateWeight_pos N j β (by omega)).le
    exact mul_nonneg hkr (mass_deficit_bounds (fun j => stateWeight N j β) b k hk'.2 hw).1
  linarith only [heq, hsum]

end

end CurieWeiss
