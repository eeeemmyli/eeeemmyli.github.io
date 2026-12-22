module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalRegulator
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.RawNaturalAdaptation
import Mathlib.Topology.Order.Compact

/-! Actual continuous compact maximum and equality-hit criterion. The maximum
is a literal supremum, not a choice of an arbitrary maximizer. Its Borel and
raw-natural measurability are derived for the constructed response. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def compactMaximum (T : ℝ≥0) (Y : C(Icc 0 T,ℝ)) : ℝ := sSup (Set.range Y)

private theorem compactMaximum_nonempty (T : ℝ≥0) (Y : C(Icc 0 T,ℝ)) :
    (Set.range Y).Nonempty := ⟨Y ⟨0,by simp⟩,⟨⟨0,by simp⟩,rfl⟩⟩

private theorem compactMaximum_bdd (T : ℝ≥0) (Y : C(Icc 0 T,ℝ)) :
    BddAbove (Set.range Y) := (isCompact_range Y.continuous).bddAbove

private theorem compactMaximum_attained (T : ℝ≥0) (Y : C(Icc 0 T,ℝ)) :
    ∃ q : Icc 0 T,Y q=compactMaximum T Y :=
  (isCompact_range Y.continuous).sSup_mem (compactMaximum_nonempty T Y)

private theorem compactMaximum_one_sided (T : ℝ≥0) (Y Z : C(Icc 0 T,ℝ)) :
    compactMaximum T Y≤compactMaximum T Z+dist Y Z := by
  apply csSup_le (compactMaximum_nonempty T Y)
  rintro r ⟨q,rfl⟩
  have hd := ContinuousMap.dist_apply_le_dist (f := Y) (g := Z) q
  rw [Real.dist_eq] at hd
  have hb : Z q≤compactMaximum T Z := le_csSup (compactMaximum_bdd T Z) ⟨q,rfl⟩
  linarith [(abs_le.mp hd).2]

private theorem compactMaximum_lipschitz (T : ℝ≥0) : LipschitzWith 1 (compactMaximum T) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  have ha := compactMaximum_one_sided T Y Z
  have hb := compactMaximum_one_sided T Z Y
  rw [dist_comm Z Y] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem continuous_equality_hit_iff_maximum (Z : C(ℝ≥0,ℝ)) (b : ℝ)
    (hinit : Z 0≤b) (T : ℝ≥0) :
    (∃ r : ℝ≥0,r≤T ∧ Z r=b) ↔ b≤compactMaximum T (driverRestriction T Z) := by
  constructor
  · rintro ⟨r,hr,he⟩
    have H := le_csSup (compactMaximum_bdd T (driverRestriction T Z))
      (show Z r∈Set.range (driverRestriction T Z) from ⟨⟨r,zero_le,hr⟩,rfl⟩)
    rwa [he] at H
  · intro hb
    obtain ⟨q,hq⟩ := compactMaximum_attained T (driverRestriction T Z)
    have hbq : b≤Z q.val := by
      change b≤driverRestriction T Z q
      rw [hq]
      exact hb
    have hv := intermediate_value_Icc (show (0 : ℝ≥0)≤q.val from zero_le)
      Z.continuous.continuousOn ⟨hinit,hbq⟩
    obtain ⟨r,hr,he⟩ := hv
    exact ⟨r,hr.2.trans q.property.2,he⟩

private theorem canonicalPrefix_measurable_natural (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    Measurable[actualBrownianNatural T] (fun W : C(ℝ≥0,ℝ) =>
      driverRestriction T (canonicalResponseMap h hp z hz f L hf hh W)) := by
  letI : MeasurableSpace C(ℝ≥0,ℝ) := actualBrownianNatural T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  change Measurable[actualBrownianNatural T] (fun W : C(ℝ≥0,ℝ) =>
    canonicalResponseMap h hp z hz f L hf hh W q.val)
  exact (canonicalResponse_measurable_natural h hp z hz f L hf hh q.val).mono
    (actualBrownianNatural.mono q.property.2) le_rfl

private theorem canonicalMaximum_measurable_natural (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    Measurable[actualBrownianNatural T] (fun W : C(ℝ≥0,ℝ) =>
      compactMaximum T (driverRestriction T (canonicalResponseMap h hp z hz f L hf hh W))) :=
  (compactMaximum_lipschitz T).continuous.measurable.comp
    (canonicalPrefix_measurable_natural h hp z hz f L hf hh T)

private theorem canonical_equality_hit_iff_maximum (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    (∃ r : ℝ≥0,r≤T ∧ canonicalResponseMap h hp z hz f L hf hh W r=b) ↔
      b≤compactMaximum T (driverRestriction T (canonicalResponseMap h hp z hz f L hf hh W)) := by
  apply continuous_equality_hit_iff_maximum
  rw [canonicalResponse_initial]
  exact hzb

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
