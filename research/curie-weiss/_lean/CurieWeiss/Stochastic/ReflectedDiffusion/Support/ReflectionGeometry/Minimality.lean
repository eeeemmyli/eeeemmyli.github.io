module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.RunningMaximum

/-! Private minimality of the literal regulator among nonnegative monotone
corrections keeping the path above the source barrier. No SDE is assumed. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private lemma regulator_minimal_correction (Y : C(ℝ≥0, ℝ)) (L : ℝ≥0 → ℝ)
    (hLnonneg : ∀ r, 0 ≤ L r) (hLmono : Monotone L)
    (hbarrier : ∀ r, -1 ≤ Y r + L r) (t : ℝ≥0) :
    regulator Y t ≤ L t := by
  apply csSup_le (regulator_image_nonempty Y t)
  rintro x ⟨r, hr, rfl⟩
  apply max_le (hLnonneg t)
  have hleft := hbarrier r
  have horder := hLmono hr.2
  linarith

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
