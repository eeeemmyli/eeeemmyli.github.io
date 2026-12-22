module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.RegulatorRestart
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.FiniteHorizon
import Mathlib.Topology.ContinuousMap.Interval

/-! Equation-relevant concatenation of unreflected inputs. The seam is
proved compatible; the regulator and reflected values are identified from
actual running-regulator bounds and the admitted restart identity. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def inputConcatenation (s h : ℝ≥0) (U V : C(ℝ≥0, ℝ))
    (hV : V 0 = U s + regulator U s) : C(Icc 0 (s+h), ℝ) := by
  letI : Fact ((0 : ℝ≥0) ≤ s) := ⟨zero_le⟩
  letI : Fact (s ≤ s+h) := ⟨le_add_of_nonneg_right zero_le⟩
  let A : C(Icc 0 s, ℝ) := ⟨fun t => U t.val, by fun_prop⟩
  let B : C(Icc s (s+h), ℝ) := ⟨fun t => V (t.val-s)-regulator U s, by fun_prop⟩
  have hm : A ⊤ = B ⊥ := by
    change U s = V (s-s)-regulator U s
    rw [tsub_self,hV]
    ring
  exact ContinuousMap.concatCM ⟨(A,B),hm⟩

private theorem inputConcatenation_left (s h : ℝ≥0) (U V : C(ℝ≥0, ℝ))
    (hV : V 0 = U s + regulator U s) (q : ℝ≥0) (hq : q ≤ s) :
    horizonExtension (s+h) (inputConcatenation s h U V hV) q = U q := by
  rw [horizonExtension_apply (s+h) _ q ⟨zero_le,hq.trans (le_add_of_nonneg_right zero_le)⟩]
  letI : Fact ((0 : ℝ≥0) ≤ s) := ⟨zero_le⟩
  letI : Fact (s ≤ s+h) := ⟨le_add_of_nonneg_right zero_le⟩
  unfold inputConcatenation
  exact ContinuousMap.concatCM_left hq

private theorem inputConcatenation_right (s h : ℝ≥0) (U V : C(ℝ≥0, ℝ))
    (hV : V 0 = U s + regulator U s) (r : ℝ≥0) (hr : r ≤ h) :
    horizonExtension (s+h) (inputConcatenation s h U V hV) (s+r) =
      V r-regulator U s := by
  rw [horizonExtension_apply (s+h) _ (s+r) ⟨zero_le,by simpa only [add_comm] using add_le_add_left hr s⟩]
  letI : Fact ((0 : ℝ≥0) ≤ s) := ⟨zero_le⟩
  letI : Fact (s ≤ s+h) := ⟨le_add_of_nonneg_right zero_le⟩
  unfold inputConcatenation
  rw [ContinuousMap.concatCM_right
    (show s ≤ s+r from le_add_of_nonneg_right zero_le)]
  change V ((s+r)-s)-regulator U s = V r-regulator U s
  rw [add_tsub_cancel_left]

private theorem inputConcatenation_regulator_at_seam (s h : ℝ≥0) (U V : C(ℝ≥0, ℝ))
    (hV : V 0 = U s + regulator U s) :
    regulator (horizonExtension (s+h) (inputConcatenation s h U V hV)) s =
      regulator U s := by
  have H := regulator_uniform_lipschitz
    (horizonExtension (s+h) (inputConcatenation s h U V hV)) U s 0 le_rfl (by
      intro q hq
      rw [inputConcatenation_left s h U V hV q hq.2,sub_self,abs_zero])
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm H (abs_nonneg _)))

private theorem inputConcatenation_reflection_right (s h : ℝ≥0) (U V : C(ℝ≥0, ℝ))
    (hV : V 0 = U s + regulator U s) (t : ℝ≥0) (ht : t ≤ h) :
    let E := horizonExtension (s+h) (inputConcatenation s h U V hV)
    E (s+t)+regulator E (s+t) = V t+regulator V t := by
  let E := horizonExtension (s+h) (inputConcatenation s h U V hV)
  have hagree : ∀ r ∈ Icc 0 t, restartInput E s r = V r := by
    intro r hr
    change E (s+r)+regulator E s = V r
    dsimp only [E]
    rw [inputConcatenation_right s h U V hV r (hr.2.trans ht),
      inputConcatenation_regulator_at_seam s h U V hV]
    ring
  have H := reflection_uniform_lipschitz (restartInput E s) V t 0 le_rfl (by
    intro r hr
    rw [hagree r hr,sub_self,abs_zero])
  have he := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (show |(restartInput E s t+regulator (restartInput E s) t)-
      (V t+regulator V t)| ≤ 0 by simpa only [mul_zero] using H) (abs_nonneg _)))
  rw [reflection_restart] at he
  exact he

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
