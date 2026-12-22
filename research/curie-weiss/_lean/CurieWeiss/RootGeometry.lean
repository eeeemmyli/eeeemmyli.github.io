module

public import CurieWeiss.ArtanhEstimates
public import Mathlib.Topology.Order.IntermediateValue

/-!
Existence and uniqueness of the original positive Curie-Weiss well.

Strategy: the cubic bounds put a root between sqrt(delta) and sqrt(3*delta).
The upper cubic bound also implies positivity of the derivative of
artanh(x)/x on (0,1), proving uniqueness without postulating a root.
This closes the root-existence obligation used by the previously verified
root bounds. All parameter restrictions are the original ones.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace CurieWeiss

theorem artanh_ratio_strictMono :
    StrictMonoOn (fun x : ℝ => Real.artanh x / x) (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt (fun y : ℝ => Real.artanh y / y)
        ((x / (1 - x ^ 2) - Real.artanh x) / x ^ 2) x := by
    convert (hasDerivAt_artanh_exact x ⟨by linarith [hx.1], hx.2⟩).div
      (hasDerivAt_id x) hx.1.ne' using 1
    · funext y
      rfl
    · simp only [id_eq]
      ring
  have hp (x : ℝ) (hx : x ∈ Ioo 0 1) :
      0 < (x / (1 - x ^ 2) - Real.artanh x) / x ^ 2 := by
    have hden := one_sub_sq_pos_of_mem x ⟨by linarith [hx.1], hx.2⟩
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hden)).mp
      (artanh_cubic_upper x hx.1.le hx.2)
    have hnum : Real.artanh x * (1 - x ^ 2) < x := by
      nlinarith only [h, pow_pos hx.1 3]
    have hpos : 0 < x / (1 - x ^ 2) - Real.artanh x := by
      apply sub_pos.mpr
      exact (lt_div_iff₀ hden).2 hnum
    exact div_pos hpos (sq_pos_of_pos hx.1)
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := interior_subset hx
    rw [(hd x hx').deriv]
    exact hp x hx'

theorem curieWeiss_root_unique (δ s t : ℝ) (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hsroot : Real.artanh s = (1 + δ) * s)
    (htroot : Real.artanh t = (1 + δ) * t) : s = t := by
  apply artanh_ratio_strictMono.injOn hs ht
  change Real.artanh s / s = Real.artanh t / t
  rw [hsroot, htroot, mul_div_cancel_right₀ _ hs.1.ne', mul_div_cancel_right₀ _ ht.1.ne']

theorem curieWeiss_root_exists (δ : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Real.artanh s = (1 + δ) * s := by
  let a := Real.sqrt δ
  let b := Real.sqrt (3 * δ)
  have ha : 0 < a := Real.sqrt_pos_of_pos hδ
  have hb : 0 < b := Real.sqrt_pos_of_pos (mul_pos (by norm_num) hδ)
  have ha2 : a ^ 2 = δ := Real.sq_sqrt hδ.le
  have hb2 : b ^ 2 = 3 * δ := Real.sq_sqrt (by positivity)
  have ha3 : a ^ 3 = δ * a := by
    calc
      a ^ 3 = a ^ 2 * a := by ring
      _ = δ * a := by rw [ha2]
  have hb3 : b ^ 3 = (3 * δ) * b := by
    calc
      b ^ 3 = b ^ 2 * b := by ring
      _ = (3 * δ) * b := by rw [hb2]
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  have hfa : thermodynamicSlope (1 + δ) a ≤ 0 := by
    have hden := one_sub_sq_pos_of_mem a ⟨by linarith, ha1⟩
    have hu := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hden)).mp
      (artanh_cubic_upper a ha.le ha1)
    rw [ha2, ha3] at hu
    have hcross : (Real.artanh a - (1 + δ) * a) * (3 * (1 - a ^ 2)) ≤ 0 := by
      have hsmall : 0 ≤ δ * a * (2 - 3 * δ) :=
        mul_nonneg (mul_nonneg hδ.le ha.le) (by linarith)
      rw [ha2]
      nlinarith only [hu, hsmall]
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hden)).mp
    simpa only [thermodynamicSlope, zero_mul] using hcross
  have hfb : 0 ≤ thermodynamicSlope (1 + δ) b := by
    have hl := artanh_cubic_lower b hb.le hb1
    rw [hb3] at hl
    unfold thermodynamicSlope
    nlinarith only [hl]
  have hc : ContinuousOn (thermodynamicSlope (1 + δ)) (Icc a b) := by
    intro x hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hb1⟩
    exact ((hasDerivAt_artanh_exact x hx').continuousAt.sub
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hab hc ⟨hfa, hfb⟩
  refine ⟨s, ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb1⟩, ?_⟩
  unfold thermodynamicSlope at heq
  linarith only [heq]

theorem curieWeiss_root_existsUnique (δ : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    ∃! s, s ∈ Ioo (0 : ℝ) 1 ∧ Real.artanh s = (1 + δ) * s := by
  obtain ⟨s, hs, hroot⟩ := curieWeiss_root_exists δ hδ hδ0
  refine ⟨s, ⟨hs, hroot⟩, ?_⟩
  intro t ht
  exact curieWeiss_root_unique δ t s ht.1 hs ht.2 hroot

noncomputable section

/-- The physical positive well; the outside-domain value plays no mathematical role. -/
def positiveWell (δ : ℝ) : ℝ :=
  if h : 0 < δ ∧ δ ≤ 1 / 100 then Classical.choose (curieWeiss_root_exists δ h.1 h.2) else 0

theorem positiveWell_spec (δ : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    positiveWell δ ∈ Ioo (0 : ℝ) 1 ∧ Real.artanh (positiveWell δ) = (1 + δ) * positiveWell δ := by
  unfold positiveWell
  rw [dite_eq_left ⟨hδ, hδ0⟩]
  exact Classical.choose_spec (curieWeiss_root_exists δ hδ hδ0)

theorem positiveWell_bounds (δ : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ 1 / 100) :
    3 * δ / (1 + 3 * δ) ≤ positiveWell δ ^ 2 ∧ positiveWell δ ^ 2 ≤ 3 * δ := by
  obtain ⟨hs, heq⟩ := positiveWell_spec δ hδ hδ0
  exact curieWeiss_root_bounds δ (positiveWell δ) hδ hs heq

end

end CurieWeiss
