module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.RunningMaximum

/-! Private continuity of the literal lower-reflection regulator. No stochastic
process, SDE, Brownian law or new public interface is defined here. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private lemma unit_interval_scaling (t : ℝ≥0) :
    (fun u : ℝ≥0 => t * u) '' Icc 0 1 = Icc 0 t := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨zero_le, by simpa using mul_le_mul_of_nonneg_left hu.2 (zero_le : 0 ≤ t)⟩
  · intro hr
    by_cases ht : t = 0
    · subst t
      have hzero : r = 0 := le_antisymm hr.2 zero_le
      subst r
      exact ⟨0, by simp, by simp⟩
    · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
      refine ⟨r / t, ⟨zero_le, (div_le_one hpos).mpr hr.2⟩, ?_⟩
      change t * (r / t) = r
      rw [mul_comm, div_mul_cancel₀ _ ht]

private lemma regulator_fixed_compact_image (Y : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    (fun r : ℝ≥0 => max (0 : ℝ) (-1 - Y r)) '' Icc 0 t =
      (fun u : ℝ≥0 => max (0 : ℝ) (-1 - Y (t * u))) '' Icc 0 1 := by
  rw [← unit_interval_scaling t, Set.image_image]

private lemma regulator_continuous (Y : C(ℝ≥0, ℝ)) :
    Continuous (regulator Y) := by
  have hjoint : Continuous (fun z : ℝ≥0 × ℝ≥0 => max (0 : ℝ) (-1 - Y (z.1 * z.2))) := by
    fun_prop
  have h := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) 1)).continuous_sSup
    (f := fun t u : ℝ≥0 => max (0 : ℝ) (-1 - Y (t * u))) hjoint
  have heq : regulator Y = fun t : ℝ≥0 =>
      sSup ((fun u : ℝ≥0 => max (0 : ℝ) (-1 - Y (t * u))) '' Icc 0 1) := by
    funext t
    exact congrArg sSup (regulator_fixed_compact_image Y t)
  rw [heq]
  exact h

private lemma reflected_path_continuous (Y : C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ≥0 => Y t + regulator Y t) :=
  Y.continuous.add (regulator_continuous Y)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
