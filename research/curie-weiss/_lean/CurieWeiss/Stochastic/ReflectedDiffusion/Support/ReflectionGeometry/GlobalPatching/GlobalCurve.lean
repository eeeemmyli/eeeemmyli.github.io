module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CoherentPrefixes

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem prefixTime_monotone (h : ℝ≥0) : Monotone (prefixTime h) := by
  intro m n hmn
  rw [prefixTime_eq_mul,prefixTime_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) zero_le

private theorem solvedPrefix_agree (h : ℝ≥0) (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (m n : ℕ) (hmn : m≤n) (r : ℝ≥0) (hr : r≤prefixTime h m) :
    horizonExtension (prefixTime h n) (solvedPrefix h D hD f L hf hh n).val r =
      horizonExtension (prefixTime h m) (solvedPrefix h D hD f L hf hh m).val r := by
  induction n generalizing m with
  | zero =>
    have hm : m=0 := Nat.eq_zero_of_le_zero hmn
    subst m
    rfl
  | succ n ih =>
    by_cases hm : m=n+1
    · subst m; rfl
    · have hmn' : m≤n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn hm)
      have hrn : r≤prefixTime h n := hr.trans (prefixTime_monotone h hmn')
      apply (solvedPrefix_next_agrees h D hD f L hf hh n r hrn).trans
      exact ih m hmn' hr

private theorem prefixTime_cover (h : ℝ≥0) (hpos : 0<h) :
    ∀ r : ℝ≥0, ∃ n : ℕ, Icc 0 (prefixTime h n) ∈ 𝓝 r := by
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt (r/h)
  have hr : r<prefixTime h n := by
    rw [prefixTime_eq_mul]
    exact (div_lt_iff₀ hpos).mp hn
  refine ⟨n,?_⟩
  have he : Icc (0:ℝ≥0) (prefixTime h n) = Iic (prefixTime h n) := by
    ext x
    simp only [mem_Icc,mem_Iic,zero_le,true_and]
  rw [he]
  exact Iic_mem_nhds hr

private theorem solvedPrefix_overlap (h : ℝ≥0) (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (m n : ℕ) (r : ℝ≥0) (hm : r ∈ Icc 0 (prefixTime h m))
    (hn : r ∈ Icc 0 (prefixTime h n)) :
    (solvedPrefix h D hD f L hf hh m).val ⟨r,hm⟩ =
      (solvedPrefix h D hD f L hf hh n).val ⟨r,hn⟩ := by
  rcases le_total m n with hmn | hnm
  · have H := solvedPrefix_agree h D hD f L hf hh m n hmn r hm.2
    rw [horizonExtension_apply _ _ r hn,horizonExtension_apply _ _ r hm] at H
    exact H.symm
  · have H := solvedPrefix_agree h D hD f L hf hh n m hnm r hn.2
    rw [horizonExtension_apply _ _ r hm,horizonExtension_apply _ _ r hn] at H
    exact H

private def globalReflectedCurve (h : ℝ≥0) (hpos : 0<h) (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) : C(ℝ≥0,ℝ) :=
  ContinuousMap.liftCover (fun n : ℕ => Icc 0 (prefixTime h n))
    (fun n => (solvedPrefix h D hD f L hf hh n).val)
    (solvedPrefix_overlap h D hD f L hf hh) (prefixTime_cover h hpos)

private theorem globalReflectedCurve_prefix (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (n : ℕ) (r : Icc 0 (prefixTime h n)) :
    globalReflectedCurve h hpos D hD f L hf hh r.val =
      (solvedPrefix h D hD f L hf hh n).val r :=
  ContinuousMap.liftCover_coe (S := fun k : ℕ => Icc 0 (prefixTime h k))
    (φ := fun k => (solvedPrefix h D hD f L hf hh k).val)
    (hφ := solvedPrefix_overlap h D hD f L hf hh)
    (hS := prefixTime_cover h hpos) (i := n) r

private def globalUnreflectedInput (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) : C(ℝ≥0,ℝ) :=
  ⟨fun t => D t + ∫ r in (0:ℝ)..(t:ℝ),
    f (globalReflectedCurve h hpos D hD f L hf hh (Real.toNNReal r)),
    D.continuous.add ((intervalIntegral.differentiable_integral_of_continuous
      (f.continuous.comp ((globalReflectedCurve h hpos D hD f L hf hh).continuous.comp
        continuous_real_toNNReal))).continuous.comp NNReal.continuous_coe)⟩

private theorem globalUnreflectedInput_prefix (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (n : ℕ) (q : ℝ≥0)
    (hq : q≤prefixTime h n) :
    globalUnreflectedInput h hpos D hD f L hf hh q =
      prefixDriftInput (prefixTime h n) D f (solvedPrefix h D hD f L hf hh n).val q := by
  rw [prefixDriftInput_eval _ _ _ _ q hq]
  change D q + (∫ r in (0:ℝ)..(q:ℝ),
    f (globalReflectedCurve h hpos D hD f L hf hh (Real.toNNReal r))) = _
  congr 1
  apply drift_integral_congr_prefix
  intro r hr
  rw [globalReflectedCurve_prefix h hpos D hD f L hf hh n ⟨r,zero_le,hr.trans hq⟩,
    horizonExtension_apply _ _ r ⟨zero_le,hr.trans hq⟩]

private theorem globalReflectedCurve_equation (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    globalReflectedCurve h hpos D hD f L hf hh t =
      globalUnreflectedInput h hpos D hD f L hf hh t +
      regulator (globalUnreflectedInput h hpos D hD f L hf hh) t := by
  obtain ⟨n,hn⟩ := prefixTime_cover h hpos t
  have ht : t≤prefixTime h n := (mem_of_mem_nhds hn).2
  let U := prefixDriftInput (prefixTime h n) D f (solvedPrefix h D hD f L hf hh n).val
  let G := globalUnreflectedInput h hpos D hD f L hf hh
  have H := reflection_uniform_lipschitz G U t 0 le_rfl (by
    intro r hr
    rw [globalUnreflectedInput_prefix h hpos D hD f L hf hh n r (hr.2.trans ht),sub_self,abs_zero])
  have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (show |(G t+regulator G t)-(U t+regulator U t)|≤0 by simpa only [mul_zero] using H)
      (abs_nonneg _)))
  have hp := congrArg (fun Q : C(Icc 0 (prefixTime h n),ℝ) => Q ⟨t,zero_le,ht⟩)
    (solvedPrefix h D hD f L hf hh n).property
  change U t+regulator U t=(solvedPrefix h D hD f L hf hh n).val ⟨t,zero_le,ht⟩ at hp
  calc
    _ = (solvedPrefix h D hD f L hf hh n).val ⟨t,zero_le,ht⟩ :=
      globalReflectedCurve_prefix h hpos D hD f L hf hh n ⟨t,zero_le,ht⟩
    _ = U t+regulator U t := hp.symm
    _ = _ := he.symm

private theorem globalReflectedCurve_initial (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    globalReflectedCurve h hpos D hD f L hf hh 0 = D 0 := by
  have H := globalReflectedCurve_prefix h hpos D hD f L hf hh 0 ⟨0,by simp [prefixTime]⟩
  exact H

private theorem globalReflectedCurve_barrier (h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    -1≤globalReflectedCurve h hpos D hD f L hf hh t := by
  rw [globalReflectedCurve_equation]
  exact reflected_barrier _ t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
