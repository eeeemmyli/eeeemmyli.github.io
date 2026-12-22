module

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

                                                                          
                                                                     
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def regulator (Y : C(ℝ≥0, ℝ)) (t : ℝ≥0) : ℝ :=
  sSup ((fun r : ℝ≥0 => max 0 (-1 - Y r)) '' Icc 0 t)

private lemma regulator_image_nonempty (Y : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    ((fun r : ℝ≥0 => max 0 (-1 - Y r)) '' Icc 0 t).Nonempty := by
  exact ⟨max 0 (-1 - Y 0), ⟨0, by simp, rfl⟩⟩

private lemma regulator_image_bddAbove (Y : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    BddAbove ((fun r : ℝ≥0 => max 0 (-1 - Y r)) '' Icc 0 t) := by
  have hc : Continuous (fun r : ℝ≥0 => max (0 : ℝ) (-1 - Y r)) := by fun_prop
  exact (isCompact_Icc.image hc).bddAbove

private lemma regulator_dominates (Y : C(ℝ≥0, ℝ)) (t r : ℝ≥0)
    (hr : r ∈ Icc 0 t) : max 0 (-1 - Y r) ≤ regulator Y t := by
  exact le_csSup (regulator_image_bddAbove Y t) ⟨r, hr, rfl⟩

private lemma regulator_nonneg (Y : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    0 ≤ regulator Y t := by
  exact le_trans (le_max_left _ _) (regulator_dominates Y t 0 (by simp))

private lemma reflected_barrier (Y : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    -1 ≤ Y t + regulator Y t := by
  have h := regulator_dominates Y t t (by simp)
  have hmax : -1 - Y t ≤ max 0 (-1 - Y t) := le_max_right _ _
  linarith

private lemma regulator_monotone (Y : C(ℝ≥0, ℝ)) : Monotone (regulator Y) := by
  intro t u htu
  apply csSup_le (regulator_image_nonempty Y t)
  rintro x ⟨r, hr, rfl⟩
  exact regulator_dominates Y u r ⟨hr.1, hr.2.trans htu⟩

private lemma regulator_zero (Y : C(ℝ≥0, ℝ)) (hY : -1 ≤ Y 0) :
    regulator Y 0 = 0 := by
  have h : -1 - Y 0 ≤ 0 := by linarith
  simp [regulator, max_eq_left h]

private lemma regulator_one_sided (Y Z : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (d : ℝ) (hd : 0 ≤ d)
    (hYZ : ∀ r ∈ Icc 0 t, |Y r - Z r| ≤ d) :
    regulator Y t ≤ regulator Z t + d := by
  apply csSup_le (regulator_image_nonempty Y t)
  rintro x ⟨r, hr, rfl⟩
  apply max_le
  · exact add_nonneg (regulator_nonneg Z t) hd
  · have hz := regulator_dominates Z t r hr
    have hm : -1 - Z r ≤ max 0 (-1 - Z r) := le_max_right _ _
    have hy := (abs_le.mp (hYZ r hr)).1
    linarith

private lemma regulator_uniform_lipschitz (Y Z : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (d : ℝ) (hd : 0 ≤ d)
    (hYZ : ∀ r ∈ Icc 0 t, |Y r - Z r| ≤ d) :
    |regulator Y t - regulator Z t| ≤ d := by
  have hleft := regulator_one_sided Y Z t d hd hYZ
  have hrev : ∀ r ∈ Icc 0 t, |Z r - Y r| ≤ d := by
    intro r hr
    simpa only [abs_sub_comm] using hYZ r hr
  have hright := regulator_one_sided Z Y t d hd hrev
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma reflection_uniform_lipschitz (Y Z : C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (d : ℝ) (hd : 0 ≤ d)
    (hYZ : ∀ r ∈ Icc 0 t, |Y r - Z r| ≤ d) :
    |(Y t + regulator Y t) - (Z t + regulator Z t)| ≤ 2 * d := by
  have ht := hYZ t (by simp)
  have hk := regulator_uniform_lipschitz Y Z t d hd hYZ
  calc
    _ = |(Y t - Z t) + (regulator Y t - regulator Z t)| := by congr 1 <;> ring
    _ ≤ |Y t - Z t| + |regulator Y t - regulator Z t| := abs_add_le _ _
    _ ≤ d + d := add_le_add ht hk
    _ = 2 * d := by ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
