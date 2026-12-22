module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ContactSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.IntervalUniqueness

/-! Generic pathwise contact costs for arbitrary continuous source solutions.
Canonical contact results are not applied outside their canonical hypotheses. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def sourceContactSum (X R : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n),(X (dyadicLeft T n i).val+1)*
    (R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)

private theorem source_strict_increment_contact (X R : C(ℝ≥0,ℝ))
    (hbar : ∀ t,-1≤X t) (hcontact : ∀ s t,s≤t →
      (∀ r∈Ioc s t,-1<X r) → R t=R s)
    (s t : ℝ≥0) (hst : s≤t) (hinc : R s<R t) :
    ∃ r∈Ioc s t,X r=(-1:ℝ) := by
  by_contra hn
  have hfree : ∀ r∈Ioc s t,-1<X r := by
    intro r hr
    rcases lt_or_eq_of_le (hbar r) with H|H
    · exact H
    · exact False.elim (hn ⟨r,hr,H.symm⟩)
  exact (ne_of_gt hinc) (hcontact s t hst hfree)

private theorem source_contact_sum_error (X R : C(ℝ≥0,ℝ))
    (hzero : R 0=0) (hmono : Monotone R) (hbar : ∀ t,-1≤X t)
    (hcontact : ∀ s t,s≤t → (∀ r∈Ioc s t,-1<X r) → R t=R s)
    (T : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ n,(dyadicStepWidth T n:ℝ)<δ →
      |sourceContactSum X R T n|≤ε*R T := by
  have hG : ContinuousOn (fun r : ℝ≥0 => X r) (Icc 0 T) := X.continuous.continuousOn
  have hu := CompactSpace.uniformContinuous_of_continuous hG.domRestrict
  obtain ⟨δ,hδ,hcost⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro n hn
  have hcell (i : Fin (2^n)) :
      |(X (dyadicLeft T n i).val+1)*
        (R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)|≤
      ε*(R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val) := by
    let s := (dyadicLeft T n i).val
    let t := s+dyadicStepWidth T n
    have hst : s≤t := le_add_of_nonneg_right zero_le
    have hrt := actual_dyadic_right_endpoint_le T n i
    have hle : R s≤R t := hmono hst
    change |(X s+1)*(R t-R s)|≤ε*(R t-R s)
    by_cases he : R t=R s
    · simp only [he,sub_self,mul_zero,abs_zero,le_refl]
    · obtain ⟨r,hr,hX⟩ := source_strict_increment_contact X R hbar hcontact s t hst
        (lt_of_le_of_ne hle (Ne.symm he))
      have hd : dist (⟨s,zero_le,hst.trans hrt⟩ : Icc 0 T)
          ⟨r,zero_le,hr.2.trans hrt⟩<δ := by
        change |(s:ℝ)-(r:ℝ)|<δ
        have hsr : (s:ℝ)≤(r:ℝ) := by exact_mod_cast hr.1.le
        have hrr : (r:ℝ)≤(t:ℝ) := by exact_mod_cast hr.2
        rw [abs_of_nonpos (sub_nonpos.mpr hsr)]
        have hts : (t:ℝ)-(s:ℝ)=(dyadicStepWidth T n:ℝ) := by
          dsimp [t]
          ring
        linarith
      have hc := hcost hd
      change dist (X s) (X r)<ε at hc
      rw [hX,Real.dist_eq] at hc
      have hxc : |X s+1|≤ε := by simpa only [sub_neg_eq_add] using hc.le
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_mul_of_nonneg_right hxc (sub_nonneg.mpr hle)
  have htel : (∑ i : Fin (2^n),(R ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      R (dyadicLeft T n i).val))=R T := by
    rw [actual_dyadic_continuous_increment_sum,hzero,sub_zero]
  calc
    |sourceContactSum X R T n|≤∑ i : Fin (2^n),|(X (dyadicLeft T n i).val+1)*
      (R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)| :=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑ i : Fin (2^n),ε*(R ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      R (dyadicLeft T n i).val) := Finset.sum_le_sum (fun i _ => hcell i)
    _=ε*R T := by rw [←Finset.mul_sum,htel]

private theorem source_contact_sum_tendsto_zero (X R : C(ℝ≥0,ℝ))
    (hzero : R 0=0) (hmono : Monotone R) (hbar : ∀ t,-1≤X t)
    (hcontact : ∀ s t,s≤t → (∀ r∈Ioc s t,-1<X r) → R t=R s) (T : ℝ≥0) :
    Tendsto (sourceContactSum X R T) atTop (𝓝 (0:ℝ)) := by
  have hR : 0≤R T := by simpa only [hzero] using hmono (show (0:ℝ≥0)≤T from zero_le)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(R T+1)
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨δ,hδ,hbound⟩ := source_contact_sum_error X R hzero hmono hbar hcontact T η hη
  have hcost : η*R T<ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)<R T+1)]
    nlinarith
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (hbound n hn).trans_lt hcost

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
