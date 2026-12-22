module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Minimality
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Contact

/-! Private deterministic uniqueness under the explicit contact-interval
condition. No equivalence with Stieltjes support or stochastic uniqueness is
assumed or asserted. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private lemma correction_eq_regulator_of_contact_intervals
    (Y L : C(ℝ≥0, ℝ)) (hLzero : L 0 = 0) (hLmono : Monotone L)
    (hbarrier : ∀ r, -1 ≤ Y r + L r)
    (hcontact : ∀ s t : ℝ≥0, s ≤ t →
      (∀ r ∈ Ioc s t, -1 < Y r + L r) → L t = L s) :
    (fun t : ℝ≥0 => L t) = regulator Y := by
  have hnonneg : ∀ r, 0 ≤ L r := by
    intro r
    have h := hLmono (show (0 : ℝ≥0) ≤ r from zero_le)
    rwa [hLzero] at h
  funext t
  apply le_antisymm
  · by_contra hn
    have hlt : regulator Y t < L t := lt_of_not_ge hn
    let a : ℝ := (regulator Y t + L t) / 2
    have hKa : regulator Y t < a := by dsimp [a]; linarith
    have haL : a < L t := by dsimp [a]; linarith
    have hzero : L 0 ≤ a := by rw [hLzero]; linarith [regulator_nonneg Y t]
    obtain ⟨s, hs, hLs⟩ := (intermediate_value_Icc
      (show (0 : ℝ≥0) ≤ t from zero_le) L.continuous.continuousOn) ⟨hzero, haL.le⟩
    have hfree : ∀ r ∈ Ioc s t, -1 < Y r + L r := by
      intro r hr
      have hLsr := hLmono hr.1.le
      have hdef : -1 - Y r ≤ regulator Y t :=
        (le_max_right (0 : ℝ) (-1 - Y r)).trans
          (regulator_dominates Y t r ⟨zero_le, hr.2⟩)
      linarith
    have hsame := hcontact s t hs.2 hfree
    linarith
  · exact regulator_minimal_correction Y (fun r => L r) hnonneg hLmono hbarrier t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
