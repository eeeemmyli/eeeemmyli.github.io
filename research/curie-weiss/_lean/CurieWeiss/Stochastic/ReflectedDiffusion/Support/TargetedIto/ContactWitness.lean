module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalRegulator

/-! Actual contact witnesses and cellwise regulator costs for the genuinely
constructed reflected response. No Stieltjes integral, expected regulator
moment, or source-SDE identity is assumed. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem canonicalCorrection_strict_increment_contact
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (s t : ℝ≥0) (hst : s≤t)
    (hinc : canonicalCorrection h hp z hz f L hf hh W s <
      canonicalCorrection h hp z hz f L hf hh W t) :
    ∃ r ∈ Ioc s t, canonicalResponseMap h hp z hz f L hf hh W r = -1 := by
  by_contra hn
  have hfree : ∀ r∈Ioc s t,-1<canonicalResponseMap h hp z hz f L hf hh W r := by
    intro r hr
    rcases lt_or_eq_of_le (canonicalResponse_barrier h hp z hz f L hf hh W r) with H | H
    · exact H
    · exact False.elim (hn ⟨r,hr,H.symm⟩)
  have he := canonicalCorrection_contact h hp z hz f L hf hh W s t hst hfree
  exact (ne_of_gt hinc) he

private theorem canonicalCorrection_contact_cell_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (s t : ℝ≥0) (hst : s≤t) (g : ℝ → ℝ) (ε : ℝ)
    (hosc : ∀ r∈Ioc s t,
      |g (canonicalResponseMap h hp z hz f L hf hh W s)-
        g (canonicalResponseMap h hp z hz f L hf hh W r)| ≤ ε) :
    |(g (canonicalResponseMap h hp z hz f L hf hh W s)-g (-1))*
      (canonicalCorrection h hp z hz f L hf hh W t-
        canonicalCorrection h hp z hz f L hf hh W s)| ≤
      ε*(canonicalCorrection h hp z hz f L hf hh W t-
        canonicalCorrection h hp z hz f L hf hh W s) := by
  have hle := canonicalCorrection_monotone h hp z hz f L hf hh W hst
  by_cases he : canonicalCorrection h hp z hz f L hf hh W t =
      canonicalCorrection h hp z hz f L hf hh W s
  · simp only [he,sub_self,mul_zero,abs_zero,le_refl]
  · have hinc : canonicalCorrection h hp z hz f L hf hh W s <
        canonicalCorrection h hp z hz f L hf hh W t :=
      lt_of_le_of_ne hle (Ne.symm he)
    obtain ⟨r,hr,hcontact⟩ := canonicalCorrection_strict_increment_contact
      h hp z hz f L hf hh W s t hst hinc
    have hb := hosc r hr
    rw [hcontact] at hb
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hle)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
