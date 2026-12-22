module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericCanonicalPhysical

/-! Exact all-v physical zero first-hit identification, retaining infinity.
No finite-hit, stochastic equation, or expected-time assumption is used. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private theorem generic_canonical_stopped_hit_identity
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (W : ContinuousPath) :
    equalityHit (canonicalStoppedPath h hp z hz f L hf hh b W) b=
      canonicalEqualityHit h hp z hz f L hf hh b W := by
  let τ := canonicalEqualityHit h hp z hz f L hf hh b W
  by_cases ht : τ=∞
  · rw [canonicalStoppedPath_never h hp z hz f L hf hh b W ht]
    rfl
  · obtain ⟨r,hr,_,_⟩ := canonicalEqualityHit_attained h hp z hz f L hf hh b W ht
    have hs : equalityHit (canonicalStoppedPath h hp z hz f L hf hh b W) b≤(r:ℝ≥0∞) :=
      (equalityHit_le_iff _ _ r).mpr ⟨r,le_rfl,
        canonicalStoppedPath_after h hp z hz f L hf hh b W r hr.le⟩
    have hsf : equalityHit (canonicalStoppedPath h hp z hz f L hf hh b W) b≠∞ :=
      ne_of_lt (hs.trans_lt ENNReal.coe_lt_top)
    obtain ⟨q,hq,hval,_⟩ := equalityHit_attained _ _ hsf
    have hτq : τ≤(q:ℝ≥0∞) := by
      by_cases H : τ≤(q:ℝ≥0∞)
      · exact H
      · have hbefore : (q:ℝ≥0∞)≤τ := (lt_of_not_ge H).le
        rw [canonicalStoppedPath_before h hp z hz f L hf hh b W q hbefore] at hval
        exact (canonicalEqualityHit_le_iff h hp z hz f L hf hh b W q).mpr ⟨q,le_rfl,hval⟩
    exact le_antisymm (hs.trans_eq hr.symm) (hτq.trans_eq hq.symm)

private theorem genericCanonicalPhysical_firstZeroHit (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) :
    firstZeroHit (genericCanonicalPhysical p v h hp L hf hh W)=
      canonicalEqualityHit h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
        (transformedDriftMap p) L hf hh (lampertiChart p 0) W := by
  change equalityHit (genericCanonicalPhysical p v h hp L hf hh W) 0=_
  have he : {t : ℝ≥0 | genericCanonicalPhysical p v h hp L hf hh W t=0}=
      {t : ℝ≥0 | canonicalStoppedPath h hp (lampertiChart p v.val)
        (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh (lampertiChart p 0) W t=lampertiChart p 0} := by
    ext t
    exact paper_inverse_equality_target p _
  calc
    equalityHit (genericCanonicalPhysical p v h hp L hf hh W) 0=
      equalityHit (canonicalStoppedPath h hp (lampertiChart p v.val)
        (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh (lampertiChart p 0) W) (lampertiChart p 0) := by
        unfold equalityHit
        rw [he]
    _ = _ := generic_canonical_stopped_hit_identity h hp _ _ _ L hf hh _ W

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
