module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.FullStepEquation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Restriction

/-! Genuine dependent induction of solved prefixes. No desired global
solution is an input and no witness is chosen from mere existence. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def prefixTime (h : ℝ≥0) : ℕ → ℝ≥0 := Nat.rec 0 (fun _ t => t+h)

private theorem prefixTime_eq_mul (h : ℝ≥0) (n : ℕ) : prefixTime h n = (n:ℝ≥0)*h := by
  induction n with
  | zero => simp [prefixTime]
  | succ n hn =>
    change prefixTime h n+h = ((n+1:ℕ):ℝ≥0)*h
    rw [hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

private def solvedPrefix (h : ℝ≥0) (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    (n : ℕ) → {Y : C(Icc 0 (prefixTime h n),ℝ) //
      horizonPicard (prefixTime h n) f (driverRestriction (prefixTime h n) D) Y = Y} := by
  let B : C(Icc (0:ℝ≥0) 0,ℝ) := ContinuousMap.const _ (D 0)
  have hb : horizonPicard 0 f (driverRestriction 0 D) B = B := by
    ext t
    have ht : t.val = 0 := le_antisymm t.property.2 zero_le
    have he : t = ⟨0,by simp⟩ := Subtype.ext ht
    subst t
    have hz : -1 ≤ (driverRestriction 0 D+horizonPrimitive 0 f B) ⟨0,by simp⟩ := by
      rw [ContinuousMap.add_apply,horizonPrimitive_initial,add_zero]
      change -1 ≤ D 0
      exact hD
    exact (horizonReflection_initial 0 (driverRestriction 0 D+horizonPrimitive 0 f B) hz).trans
      (by simp [driverRestriction,horizonPrimitive_initial,B])
  exact Nat.rec (motive := fun n => {Y : C(Icc 0 (prefixTime h n),ℝ) //
      horizonPicard (prefixTime h n) f (driverRestriction (prefixTime h n) D) Y = Y})
    ⟨B,hb⟩
    (fun n P => ⟨extendedStepPath (prefixTime h n) h D f P.val L hf hh P.property,
      extendedStepPath_fixed (prefixTime h n) h D f P.val L hf hh P.property⟩)

private theorem solvedPrefix_next_agrees (h : ℝ≥0) (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (n : ℕ) (r : ℝ≥0) (hr : r ≤ prefixTime h n) :
    horizonExtension (prefixTime h (n+1)) (solvedPrefix h D hD f L hf hh (n+1)).val r =
      horizonExtension (prefixTime h n) (solvedPrefix h D hD f L hf hh n).val r := by
  exact extendedStepPath_prefix (prefixTime h n) h D f
    (solvedPrefix h D hD f L hf hh n).val L hf hh
    (solvedPrefix h D hD f L hf hh n).property r hr

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
