module

public import CurieWeiss.Dynamics
public import Mathlib.Algebra.BigOperators.Intervals

/-!
Deterministic Green formula underlying J3 and direct (1).

Intuition: conductance times a decrement of the backward solution is the
stationary mass accumulated up to that edge. Summing those decrements from
the initial state to the absorbing state yields the finite Green sum.

Strategy: prove the sum's decrement and flux identities exactly, then prove
uniqueness from the reflecting flux and interior flux recurrence. Finally
specialize to the original heat-bath rates by proved detailed balance.

These are finite-dimensional algebraic results. No CTMC is constructed here;
identification with an expected stopping time is a separate open obligation.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace CurieWeiss

noncomputable section

/-- Includes the state at the edge's left endpoint, as in M_k. -/
def prefixMass (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), w j

def greenSum (c w : ℕ → ℝ) (b i : ℕ) : ℝ :=
  ∑ k ∈ Ico i b, prefixMass w k / c k

theorem prefixMass_zero (w : ℕ → ℝ) : prefixMass w 0 = w 0 := by
  simp [prefixMass]

theorem prefixMass_succ (w : ℕ → ℝ) (k : ℕ) :
    prefixMass w (k + 1) = prefixMass w k + w (k + 1) := by
  exact sum_range_succ w (k + 1)

theorem greenSum_boundary (c w : ℕ → ℝ) (b : ℕ) : greenSum c w b b = 0 := by
  simp [greenSum]

theorem greenSum_decrement (c w : ℕ → ℝ) (b k : ℕ) (hk : k < b) :
    greenSum c w b k - greenSum c w b (k + 1) = prefixMass w k / c k := by
  have heq := sum_eq_sum_Ico_succ_bot hk (fun j => prefixMass w j / c j)
  change greenSum c w b k = _ at heq
  unfold greenSum at heq ⊢
  linarith only [heq]

theorem greenSum_flux (c w : ℕ → ℝ) (b k : ℕ) (hk : k < b) (hc : c k ≠ 0) :
    c k * (greenSum c w b k - greenSum c w b (k + 1)) = prefixMass w k := by
  rw [greenSum_decrement c w b k hk]
  exact mul_div_cancel₀ _ hc

theorem greenSum_initial_flux (c w : ℕ → ℝ) (b : ℕ) (hb : 0 < b) (hc : c 0 ≠ 0) :
    c 0 * (greenSum c w b 0 - greenSum c w b 1) = w 0 := by
  simpa only [prefixMass_zero] using greenSum_flux c w b 0 hb hc

theorem greenSum_flux_recurrence (c w : ℕ → ℝ) (b k : ℕ) (hk : k + 1 < b)
    (hc0 : c k ≠ 0) (hc1 : c (k + 1) ≠ 0) :
    c (k + 1) * (greenSum c w b (k + 1) - greenSum c w b (k + 2)) -
      c k * (greenSum c w b k - greenSum c w b (k + 1)) = w (k + 1) := by
  have hk0 : k < b := by omega
  rw [greenSum_flux c w b (k + 1) hk hc1, greenSum_flux c w b k hk0 hc0,
    prefixMass_succ]
  ring

/-- Flux recursion fixes every decrement; the absorbing value fixes the solution. -/
theorem greenSum_unique (c w u : ℕ → ℝ) (b : ℕ) (_hb : 0 < b)
    (hc : ∀ k, k < b → c k ≠ 0)
    (hu : u b = 0)
    (hzero : c 0 * (u 0 - u 1) = w 0)
    (hstep : ∀ k, k + 1 < b →
      c (k + 1) * (u (k + 1) - u (k + 2)) - c k * (u k - u (k + 1)) = w (k + 1))
    (i : ℕ) (hi : i ≤ b) : u i = greenSum c w b i := by
  have hflux : ∀ k, k < b → c k * (u k - u (k + 1)) = prefixMass w k := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [prefixMass_zero] using hzero
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hs := hstep k hk
      rw [prefixMass_succ]
      linarith only [hp, hs]
  have hback : ∀ n i, i + n = b → u i = greenSum c w b i := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have heq : j = b := by omega
      subst j
      rw [hu, greenSum_boundary]
    | succ n ih =>
      intro j hj
      have hjb : j < b := by omega
      have hn := ih (j + 1) (by omega)
      have hf := hflux j hjb
      have hd : u j - u (j + 1) = prefixMass w j / c j := by
        apply (eq_div_iff (hc j hjb)).2
        nlinarith only [hf]
      have hg := greenSum_decrement c w b j hjb
      linarith only [hn, hd, hg]
  exact hback (b - i) i (by omega)

/-- Actual finite-N conductance and weights; this definition is not an MFPT assertion. -/
def jumpGreen (N b i : ℕ) (β : ℝ) : ℝ :=
  greenSum (fun k => edgeConductance N k β) (fun j => stateWeight N j β) b i

theorem jumpGreen_exact_sum (N b i : ℕ) (β : ℝ) :
    jumpGreen N b i β =
      ∑ k ∈ Ico i b, edgeResistance N k β * (∑ j ∈ range (k + 1), stateWeight N j β) := by
  unfold jumpGreen greenSum prefixMass edgeResistance
  apply sum_congr rfl
  intro k _
  exact div_eq_inv_mul _ _

theorem jumpGreen_boundary (N b : ℕ) (β : ℝ) : jumpGreen N b b β = 0 := by
  exact greenSum_boundary _ _ b

theorem jumpGreen_initial_backward (N b : ℕ) (β : ℝ) (hb : 0 < b) (hbN : b ≤ N) :
    upwardRate N 0 β * (jumpGreen N b 1 β - jumpGreen N b 0 β) = -1 := by
  have h0 : 0 < N := lt_of_lt_of_le hb hbN
  have hf := greenSum_initial_flux (fun k => edgeConductance N k β)
    (fun j => stateWeight N j β) b hb (ne_of_gt (edgeConductance_pos N 0 β h0))
  change edgeConductance N 0 β * (jumpGreen N b 0 β - jumpGreen N b 1 β) = _ at hf
  unfold edgeConductance at hf
  have hw := stateWeight_pos N 0 β (Nat.zero_le N)
  apply mul_left_cancel₀ (ne_of_gt hw)
  nlinarith only [hf]

theorem jumpGreen_interior_backward (N b k : ℕ) (β : ℝ)
    (hk : k + 1 < b) (hbN : b ≤ N) :
    upwardRate N (k + 1) β * (jumpGreen N b (k + 2) β - jumpGreen N b (k + 1) β) +
      downwardRate N (k + 1) β * (jumpGreen N b k β - jumpGreen N b (k + 1) β) = -1 := by
  have hkN : k < N := by omega
  have hk1N : k + 1 < N := by omega
  have hf := greenSum_flux_recurrence (fun j => edgeConductance N j β)
    (fun j => stateWeight N j β) b k hk
    (ne_of_gt (edgeConductance_pos N k β hkN))
    (ne_of_gt (edgeConductance_pos N (k + 1) β hk1N))
  change edgeConductance N (k + 1) β *
    (jumpGreen N b (k + 1) β - jumpGreen N b (k + 2) β) -
      edgeConductance N k β * (jumpGreen N b k β - jumpGreen N b (k + 1) β) = _ at hf
  unfold edgeConductance at hf
  rw [detailed_balance N k β hkN] at hf
  have hw := stateWeight_pos N (k + 1) β (by omega)
  apply mul_left_cancel₀ (ne_of_gt hw)
  nlinarith only [hf]

/-- Uniqueness for the actual reflecting/absorbing heat-bath backward equations. -/
theorem jumpGreen_unique_backward (N b : ℕ) (β : ℝ) (u : ℕ → ℝ)
    (hb : 0 < b) (hbN : b ≤ N) (hu : u b = 0)
    (hzero : upwardRate N 0 β * (u 1 - u 0) = -1)
    (hstep : ∀ k, k + 1 < b →
      upwardRate N (k + 1) β * (u (k + 2) - u (k + 1)) +
        downwardRate N (k + 1) β * (u k - u (k + 1)) = -1)
    (i : ℕ) (hi : i ≤ b) : u i = jumpGreen N b i β := by
  apply greenSum_unique (fun k => edgeConductance N k β)
    (fun j => stateWeight N j β) u b hb
    (fun k hk => ne_of_gt (edgeConductance_pos N k β (by omega))) hu ?_ ?_ i hi
  · unfold edgeConductance
    nlinarith only [congrArg (fun x : ℝ => stateWeight N 0 β * x) hzero]
  · intro k hk
    unfold edgeConductance
    rw [detailed_balance N k β (by omega)]
    nlinarith only [congrArg (fun x : ℝ => stateWeight N (k + 1) β * x) (hstep k hk)]

end

end CurieWeiss
