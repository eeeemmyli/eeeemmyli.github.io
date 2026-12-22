module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceStopping

/-! Exact pathwise physical first-hit identity, including infinite hitting.
Only continuous-path geometry and already produced stopping identities are
used. No SDE identity, a.s. finiteness, or expectation is asserted. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paperStoppedResponseMap_before (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) (ht : (t:ℝ≥0∞)≤paperEqualityHit p i W) :
    paperStoppedResponseMap p i W t=paperResponseMap p i W t := by
  change paperResponseMap p i W (boundedStopClock (paperEqualityHit p i W) t)=_
  rw [boundedStopClock_before _ t ht]

private theorem paperStoppedResponseMap_after (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) (ht : paperEqualityHit p i W≤(t:ℝ≥0∞)) :
    paperStoppedResponseMap p i W t=lampertiChart p 0 := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  rw [paperEqualityHit_eq_canonical p i h hp L hf hh W] at ht
  rw [paperStoppedResponseMap_eq_canonical p i h hp L hf hh W]
  exact canonicalStoppedPath_after h hp _ _ _ L hf hh _ W t ht

private theorem paperStoppedResponseMap_never (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (ht : paperEqualityHit p i W=∞) :
    paperStoppedResponseMap p i W=paperResponseMap p i W := by
  ext t
  change paperResponseMap p i W (boundedStopClock (paperEqualityHit p i W) t)=_
  rw [ht,boundedStopClock_top]

private theorem paperStoppedResponseMap_hit_identity (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) :
    equalityHit (paperStoppedResponseMap p i W) (lampertiChart p 0)=paperEqualityHit p i W := by
  by_cases ht : paperEqualityHit p i W=∞
  · rw [paperStoppedResponseMap_never p i W ht]
    rfl
  · obtain ⟨r,hr,_,_⟩ := paperEqualityHit_attained p i W ht
    have hrt : paperEqualityHit p i W≤(r:ℝ≥0∞) := hr.le
    have hs : equalityHit (paperStoppedResponseMap p i W) (lampertiChart p 0)≤(r:ℝ≥0∞) :=
      (equalityHit_le_iff _ _ r).mpr ⟨r,le_rfl,paperStoppedResponseMap_after p i W r hrt⟩
    have hsf : equalityHit (paperStoppedResponseMap p i W) (lampertiChart p 0)≠∞ :=
      ne_of_lt (hs.trans_lt ENNReal.coe_lt_top)
    obtain ⟨q,hq,hval,_⟩ := equalityHit_attained _ _ hsf
    have hτq : paperEqualityHit p i W≤(q:ℝ≥0∞) := by
      by_cases H : paperEqualityHit p i W≤(q:ℝ≥0∞)
      · exact H
      · have hbefore : (q:ℝ≥0∞)≤paperEqualityHit p i W := (lt_of_not_ge H).le
        rw [paperStoppedResponseMap_before p i W q hbefore] at hval
        exact (equalityHit_le_iff (paperResponseMap p i W) (lampertiChart p 0) q).mpr
          ⟨q,le_rfl,hval⟩
    exact le_antisymm (hs.trans_eq hr.symm) (hτq.trans_eq hq.symm)

private theorem paperStoppedPhysicalMap_zero_iff (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) : paperStoppedPhysicalMap p i W t=0 ↔
      paperStoppedResponseMap p i W t=lampertiChart p 0 :=
  paper_inverse_equality_target p _

private theorem paperStoppedPhysicalMap_hit_identity (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) : equalityHit (paperStoppedPhysicalMap p i W) 0=paperEqualityHit p i W := by
  have he : {t : ℝ≥0 | paperStoppedPhysicalMap p i W t=0}=
      {t : ℝ≥0 | paperStoppedResponseMap p i W t=lampertiChart p 0} := by
    ext t
    exact paperStoppedPhysicalMap_zero_iff p i W t
  calc
    equalityHit (paperStoppedPhysicalMap p i W) 0=
        equalityHit (paperStoppedResponseMap p i W) (lampertiChart p 0) := by
      unfold equalityHit
      rw [he]
    _ = paperEqualityHit p i W := paperStoppedResponseMap_hit_identity p i W

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
