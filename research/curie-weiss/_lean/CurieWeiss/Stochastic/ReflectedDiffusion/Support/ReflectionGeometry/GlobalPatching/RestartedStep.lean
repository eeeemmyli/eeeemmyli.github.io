module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.LocalSolution
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.RegulatorRestart

/-! Actual restarted local solver with translated increments of the original
continuous driver. Its initial value and reflected integral equation are
proved, not assumed. This is a bounded predecessor of global concatenation. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def stepDriver (h s : ℝ≥0) (z : ℝ) (W : C(ℝ≥0, ℝ)) : C(Icc 0 h, ℝ) :=
  ⟨fun r => z + (W (s+r.val)-W s), by fun_prop⟩

private theorem stepDriver_initial (h s : ℝ≥0) (z : ℝ) (W : C(ℝ≥0, ℝ)) :
    stepDriver h s z W ⟨0, by simp⟩ = z := by
  simp [stepDriver]

private def stepSolution (h s : ℝ≥0) (z : ℝ) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    C(Icc 0 h, ℝ) := horizonSolution h f L hf hh (stepDriver h s z W)

private theorem stepSolution_characterization (h s : ℝ≥0) (z : ℝ) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    horizonPicard h f (stepDriver h s z W) (stepSolution h s z W f L hf hh) =
      stepSolution h s z W f L hf hh ∧
    ∀ Y : C(Icc 0 h, ℝ), horizonPicard h f (stepDriver h s z W) Y = Y ↔
      Y = stepSolution h s z W f L hf hh :=
  horizonSolution_characterization h f L hf hh (stepDriver h s z W)

private theorem stepSolution_initial (h s : ℝ≥0) (z : ℝ) (hz : -1 ≤ z)
    (W : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    stepSolution h s z W f L hf hh ⟨0, by simp⟩ = z := by
  have hi : -1 ≤ stepDriver h s z W ⟨0,by simp⟩ := by
    rwa [stepDriver_initial]
  have H := horizonPicard_fixed_initial h f (stepDriver h s z W)
    (stepSolution h s z W f L hf hh) (stepSolution_characterization h s z W f L hf hh).1 hi
  simpa only [stepDriver_initial] using H

private theorem stepSolution_barrier (h s : ℝ≥0) (z : ℝ) (W : C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (t : Icc 0 h) : -1 ≤ stepSolution h s z W f L hf hh t :=
  horizonPicard_fixed_barrier h f (stepDriver h s z W) _
    (stepSolution_characterization h s z W f L hf hh).1 t

private theorem stepSolution_integral_equation (h s : ℝ≥0) (z : ℝ)
    (W : C(ℝ≥0, ℝ)) (f : C(ℝ, ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (t : Icc 0 h) :
    stepSolution h s z W f L hf hh t = z + (W (s+t.val)-W s) +
      (∫ r in (0 : ℝ)..(t.val : ℝ),
        f (horizonExtension h (stepSolution h s z W f L hf hh) (Real.toNNReal r))) +
      regulator (horizonExtension h
        (stepDriver h s z W + horizonPrimitive h f (stepSolution h s z W f L hf hh))) t.val := by
  have H := congrArg (fun Y : C(Icc 0 h, ℝ) => Y t)
    (stepSolution_characterization h s z W f L hf hh).1
  change horizonExtension h
    (stepDriver h s z W + horizonPrimitive h f (stepSolution h s z W f L hf hh)) t.val +
      regulator (horizonExtension h
        (stepDriver h s z W + horizonPrimitive h f (stepSolution h s z W f L hf hh))) t.val =
      stepSolution h s z W f L hf hh t at H
  rw [horizonExtension_apply h _ t.val t.property] at H
  exact H.symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
