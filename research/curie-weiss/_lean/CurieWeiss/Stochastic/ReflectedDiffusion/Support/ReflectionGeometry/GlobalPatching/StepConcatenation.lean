module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.RestartedStep
import Mathlib.Topology.ContinuousMap.Interval

/-! Proof-restricted compatible extension by the actual restarted solver.
No source-global integral equation is inferred from topological gluing. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def stepTranslation (s h : ℝ≥0) : C(Icc s (s+h), Icc 0 h) :=
  ⟨fun t => ⟨t.val-s, zero_le, (tsub_le_iff_right).mpr (by
      simpa only [add_comm] using t.property.2)⟩, by fun_prop⟩

private def stepConcatenation (s h : ℝ≥0) (Y : C(Icc 0 s, ℝ))
    (hy : -1 ≤ Y ⟨s, zero_le, le_rfl⟩) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    C(Icc 0 (s+h), ℝ) := by
  letI : Fact ((0 : ℝ≥0) ≤ s) := ⟨zero_le⟩
  letI : Fact (s ≤ s+h) := ⟨le_add_of_nonneg_right zero_le⟩
  let R : C(Icc s (s+h), ℝ) :=
    (stepSolution h s (Y ⟨s, zero_le, le_rfl⟩) W f L hf hh).comp (stepTranslation s h)
  have hm : Y ⊤ = R ⊥ := by
    have he : stepTranslation s h (⊥ : Icc s (s+h)) = ⟨0, by simp⟩ := by
      apply Subtype.ext
      exact tsub_self s
    change Y ⊤ = stepSolution h s (Y ⟨s, zero_le, le_rfl⟩) W f L hf hh
      (stepTranslation s h ⊥)
    rw [he, stepSolution_initial h s _ hy W f L hf hh]
    rfl
  exact ContinuousMap.concatCM ⟨(Y,R),hm⟩

private theorem stepConcatenation_left (s h : ℝ≥0) (Y : C(Icc 0 s, ℝ))
    (hy : -1 ≤ Y ⟨s, zero_le, le_rfl⟩) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (t : Icc 0 (s+h)) (ht : t.val ≤ s) :
    stepConcatenation s h Y hy W f L hf hh t = Y ⟨t.val,t.property.1,ht⟩ := by
  letI : Fact ((0 : ℝ≥0) ≤ s) := ⟨zero_le⟩
  letI : Fact (s ≤ s+h) := ⟨le_add_of_nonneg_right zero_le⟩
  unfold stepConcatenation
  exact ContinuousMap.concatCM_left ht

private theorem stepConcatenation_right (s h : ℝ≥0) (Y : C(Icc 0 s, ℝ))
    (hy : -1 ≤ Y ⟨s, zero_le, le_rfl⟩) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (t : Icc 0 (s+h)) (ht : s ≤ t.val) :
    stepConcatenation s h Y hy W f L hf hh t =
      stepSolution h s (Y ⟨s,zero_le,le_rfl⟩) W f L hf hh
        (stepTranslation s h ⟨t.val,ht,t.property.2⟩) := by
  letI : Fact ((0 : ℝ≥0) ≤ s) := ⟨zero_le⟩
  letI : Fact (s ≤ s+h) := ⟨le_add_of_nonneg_right zero_le⟩
  unfold stepConcatenation
  exact ContinuousMap.concatCM_right ht

private theorem stepConcatenation_barrier (s h : ℝ≥0) (Y : C(Icc 0 s, ℝ))
    (hY : ∀ t, -1 ≤ Y t) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (t : Icc 0 (s+h)) :
    -1 ≤ stepConcatenation s h Y (hY ⟨s,zero_le,le_rfl⟩) W f L hf hh t := by
  by_cases ht : t.val ≤ s
  · rw [stepConcatenation_left _ _ _ _ _ _ _ _ _ _ ht]
    exact hY _
  · have ht' : s ≤ t.val := (le_of_lt (lt_of_not_ge ht))
    rw [stepConcatenation_right _ _ _ _ _ _ _ _ _ _ ht']
    exact stepSolution_barrier _ _ _ _ _ _ _ _ _

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
