module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalRegulator
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact

/-! Genuine first hitting time of an equality level. Empty hitting sets give
infinity by the literal complete-lattice infimum, not a chosen finite fallback.
Finite attainment follows from closedness of the actual continuous path. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def equalityHit (Z : C(ℝ≥0,ℝ)) (b : ℝ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | Z t=b})

private theorem equalityHit_of_nonempty (Z : C(ℝ≥0,ℝ)) (b : ℝ)
    (hne : ({t : ℝ≥0 | Z t=b} : Set ℝ≥0).Nonempty) :
    equalityHit Z b = (sInf {t : ℝ≥0 | Z t=b} : ℝ≥0) := by
  unfold equalityHit
  rw [sInf_image]
  exact (ENNReal.coe_sInf hne).symm

private theorem equalityHit_attained (Z : C(ℝ≥0,ℝ)) (b : ℝ)
    (hfin : equalityHit Z b≠∞) :
    ∃ r : ℝ≥0, equalityHit Z b=(r : ℝ≥0∞) ∧ Z r=b ∧ ∀ q : ℝ≥0,Z q=b → r≤q := by
  have hne : ({t : ℝ≥0 | Z t=b} : Set ℝ≥0).Nonempty := by
    by_contra hn
    have he : ({t : ℝ≥0 | Z t=b} : Set ℝ≥0)=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    apply hfin
    simp only [equalityHit,he,Set.image_empty,sInf_empty]
  have hbd : BddBelow ({t : ℝ≥0 | Z t=b} : Set ℝ≥0) := ⟨0,fun _ _ => zero_le⟩
  have hc : IsClosed ({t : ℝ≥0 | Z t=b} : Set ℝ≥0) :=
    isClosed_eq Z.continuous continuous_const
  refine ⟨sInf {t : ℝ≥0 | Z t=b},equalityHit_of_nonempty Z b hne,
    hc.csInf_mem hne hbd,?_⟩
  intro q hq
  exact csInf_le hbd hq

private theorem equalityHit_le_iff (Z : C(ℝ≥0,ℝ)) (b : ℝ) (t : ℝ≥0) :
    equalityHit Z b≤(t : ℝ≥0∞) ↔ ∃ r : ℝ≥0,r≤t ∧ Z r=b := by
  constructor
  · intro ht
    have hf : equalityHit Z b≠∞ := ne_of_lt (ht.trans_lt ENNReal.coe_lt_top)
    obtain ⟨r,hr,hval,_⟩ := equalityHit_attained Z b hf
    refine ⟨r,?_,hval⟩
    rw [hr] at ht
    exact_mod_cast ht
  · rintro ⟨r,hrt,hr⟩
    have hmem : (r : ℝ≥0∞) ∈ ((fun q : ℝ≥0 => (q : ℝ≥0∞)) '' {q : ℝ≥0 | Z q=b}) :=
      ⟨r,hr,rfl⟩
    have hle : equalityHit Z b≤(r : ℝ≥0∞) := sInf_le hmem
    have hrt' : (r : ℝ≥0∞)≤(t : ℝ≥0∞) := by exact_mod_cast hrt
    exact hle.trans hrt' 

private theorem equalityHit_eq_top_iff (Z : C(ℝ≥0,ℝ)) (b : ℝ) :
    equalityHit Z b=∞ ↔ ∀ r : ℝ≥0,Z r≠b := by
  constructor
  · intro ht r hr
    have hle := (equalityHit_le_iff Z b r).mpr ⟨r,le_rfl,hr⟩
    rw [ht] at hle
    exact (not_le_of_gt ENNReal.coe_lt_top) hle
  · intro hn
    have he : ({t : ℝ≥0 | Z t=b} : Set ℝ≥0)=∅ := by
      ext r
      change (Z r=b) ↔ False
      exact ⟨hn r,fun h => False.elim h⟩
    simp only [equalityHit,he,Set.image_empty,sInf_empty]

private def canonicalEqualityHit (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  equalityHit (canonicalResponseMap h hp z hz f L hf hh W) b

private theorem canonicalEqualityHit_attained (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (hfin : canonicalEqualityHit h hp z hz f L hf hh b W≠∞) :
    ∃ r : ℝ≥0,canonicalEqualityHit h hp z hz f L hf hh b W=(r : ℝ≥0∞) ∧
      canonicalResponseMap h hp z hz f L hf hh W r=b ∧
      ∀ q : ℝ≥0,canonicalResponseMap h hp z hz f L hf hh W q=b → r≤q :=
  equalityHit_attained _ b hfin

private theorem canonicalEqualityHit_le_iff (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (b : ℝ)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    canonicalEqualityHit h hp z hz f L hf hh b W≤(t : ℝ≥0∞) ↔
      ∃ r : ℝ≥0,r≤t ∧ canonicalResponseMap h hp z hz f L hf hh W r=b :=
  equalityHit_le_iff _ b t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
