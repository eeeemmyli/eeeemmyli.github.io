module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Continuity

/-! Private contact-support geometry of the literal lower-reflection regulator.
These are deterministic path statements, not a stochastic reflected process. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private lemma regulator_attains (Y : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    ∃ r ∈ Icc 0 u, regulator Y u = max 0 (-1 - Y r) := by
  have hc : Continuous (fun r : ℝ≥0 => max (0 : ℝ) (-1 - Y r)) := by fun_prop
  obtain ⟨r, hr, he, _⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) u)).exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr zero_le) hc.continuousOn
  exact ⟨r, hr, he⟩

private lemma regulator_increase_has_contact (Y : C(ℝ≥0, ℝ)) (t u : ℝ≥0)
    (hincrease : regulator Y t < regulator Y u) :
    ∃ r ∈ Ioc t u, Y r + regulator Y r = -1 := by
  obtain ⟨r, hr, he⟩ := regulator_attains Y u
  have hpos : 0 < regulator Y u := lt_of_le_of_lt (regulator_nonneg Y t) hincrease
  have harg : 0 < -1 - Y r := by
    by_contra hn
    have hz : max (0 : ℝ) (-1 - Y r) = 0 := max_eq_left (le_of_not_gt hn)
    rw [he, hz] at hpos
    exact (lt_irrefl 0) hpos
  have hbalance : regulator Y u = -1 - Y r := he.trans (max_eq_right harg.le)
  have hrt : t < r := by
    by_contra hn
    have hbound : regulator Y u ≤ regulator Y t := by
      rw [he]
      exact regulator_dominates Y t r ⟨hr.1, le_of_not_gt hn⟩
    exact (not_le_of_gt hincrease) hbound
  have hkr : regulator Y r = regulator Y u := by
    apply le_antisymm (regulator_monotone Y hr.2)
    rw [he]
    exact regulator_dominates Y r r (by simp)
  refine ⟨r, ⟨hrt, hr.2⟩, ?_⟩
  rw [hkr, hbalance]
  ring

private lemma regulator_constant_on_contact_free_interval
    (Y : C(ℝ≥0, ℝ)) (t u : ℝ≥0) (htu : t ≤ u)
    (hinterior : ∀ r ∈ Ioc t u, -1 < Y r + regulator Y r) :
    regulator Y u = regulator Y t := by
  apply le_antisymm
  · by_contra hn
    obtain ⟨r, hr, hcontact⟩ := regulator_increase_has_contact Y t u (lt_of_not_ge hn)
    exact (ne_of_gt (hinterior r hr)) hcontact
  · exact regulator_monotone Y htu

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
