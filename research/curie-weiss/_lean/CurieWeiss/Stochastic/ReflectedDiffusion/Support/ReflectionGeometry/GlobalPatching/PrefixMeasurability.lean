module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.GlobalCurve
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Genuine Borel dependence of the PRODUCED prefix recursion and global
curve on its admissible driver. Cover indices depend on time/step only,
never on the driver. No measurable response is supplied as a premise. -/
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private abbrev AdmissibleDriver := {D : C(ℝ≥0,ℝ) // -1≤D 0}

private def prefixMap (h : ℝ≥0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (n : ℕ) :
    AdmissibleDriver → C(Icc 0 (prefixTime h n),ℝ) :=
  fun D => (solvedPrefix h D.val D.property f L hf hh n).val

private theorem prefixMap_measurable (h : ℝ≥0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (n : ℕ) :
    Measurable (prefixMap h f L hf hh n) := by
  induction n with
  | zero =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun D : AdmissibleDriver => D.val 0)
    exact (ContinuousMap.measurable_eval 0).comp measurable_subtype_coe
  | succ n ih =>
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    let s := prefixTime h n
    by_cases hq : q.val≤s
    · have hm := (ContinuousMap.measurable_eval (⟨q.val,zero_le,hq⟩ : Icc 0 s)).comp ih
      have he : (fun D : AdmissibleDriver => prefixMap h f L hf hh (n+1) D q) =
          (fun D : AdmissibleDriver => prefixMap h f L hf hh n D ⟨q.val,zero_le,hq⟩) := by
        funext D
        have H := extendedStepPath_prefix s h D.val f (prefixMap h f L hf hh n D) L hf hh
          (solvedPrefix h D.val D.property f L hf hh n).property q.val hq
        rw [horizonExtension_apply (s+h) _ q.val q.property,
          horizonExtension_apply s _ q.val ⟨zero_le,hq⟩] at H
        exact H
      rw [he]
      exact hm
    · have hsq : s≤q.val := (lt_of_not_ge hq).le
      let r := q.val-s
      have hbound : q.val≤s+h := q.property.2
      have hr : r≤h := (tsub_le_iff_right).mpr (by
        simpa only [add_comm] using hbound)
      have heq : s+r=q.val := add_tsub_cancel_of_le hsq
      have hz : Measurable (fun D : AdmissibleDriver =>
          prefixMap h f L hf hh n D ⟨s,zero_le,le_rfl⟩) :=
        (ContinuousMap.measurable_eval (⟨s,zero_le,le_rfl⟩ : Icc 0 s)).comp ih
      have hd : Measurable (fun D : AdmissibleDriver =>
          stepDriver h s (prefixMap h f L hf hh n D ⟨s,zero_le,le_rfl⟩) D.val) := by
        apply ContinuousMap.measurable_iff_eval.mpr
        intro t
        change Measurable (fun D : AdmissibleDriver =>
          prefixMap h f L hf hh n D ⟨s,zero_le,le_rfl⟩ +
            (D.val (s+t.val)-D.val s))
        exact hz.add (((ContinuousMap.measurable_eval (s+t.val)).comp measurable_subtype_coe).sub
          ((ContinuousMap.measurable_eval s).comp measurable_subtype_coe))
      have hm := (ContinuousMap.measurable_eval (⟨r,zero_le,hr⟩ : Icc 0 h)).comp
        ((horizonSolution_measurable h f L hf hh).comp hd)
      have he : (fun D : AdmissibleDriver => prefixMap h f L hf hh (n+1) D q) =
          (fun D : AdmissibleDriver => horizonSolution h f L hf hh
            (stepDriver h s (prefixMap h f L hf hh n D ⟨s,zero_le,le_rfl⟩) D.val)
              ⟨r,zero_le,hr⟩) := by
        funext D
        have H := extendedStepPath_next s h D.val f (prefixMap h f L hf hh n D) L hf hh
          (solvedPrefix h D.val D.property f L hf hh n).property r hr
        rw [heq,horizonExtension_apply (s+h) _ q.val q.property,
          horizonExtension_apply h _ r ⟨zero_le,hr⟩] at H
        exact H
      rw [he]
      exact hm

private def globalCurveMap (h : ℝ≥0) (hpos : 0<h) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) : AdmissibleDriver → C(ℝ≥0,ℝ) :=
  fun D => globalReflectedCurve h hpos D.val D.property f L hf hh

private theorem globalCurveMap_measurable (h : ℝ≥0) (hpos : 0<h) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    Measurable (globalCurveMap h hpos f L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  obtain ⟨n,hn⟩ := prefixTime_cover h hpos t
  have ht : t ∈ Icc 0 (prefixTime h n) := mem_of_mem_nhds hn
  have hm := (ContinuousMap.measurable_eval (⟨t,ht⟩ : Icc 0 (prefixTime h n))).comp
    (prefixMap_measurable h f L hf hh n)
  have he : (fun D : AdmissibleDriver => globalCurveMap h hpos f L hf hh D t) =
      (fun D : AdmissibleDriver => prefixMap h f L hf hh n D ⟨t,ht⟩) := by
    funext D
    exact globalReflectedCurve_prefix h hpos D.val D.property f L hf hh n ⟨t,ht⟩
  rw [he]
  exact hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
