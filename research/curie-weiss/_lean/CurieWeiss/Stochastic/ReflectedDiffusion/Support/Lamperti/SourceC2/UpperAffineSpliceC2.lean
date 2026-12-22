module

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Piecewise

/-! A finite-order jet gluing lemma, with an actual proof of both derivatives
and continuity of the second derivative. No C3 regularity is assumed. -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private def upperAffineSplice (f : ℝ → ℝ) (c v d : ℝ) (y : ℝ) : ℝ :=
  if y≤c then f y else v+d*(y-c)

private theorem upperAffineSplice_hasDerivAt
    (f : ℝ → ℝ) (a b c v d : ℝ) (hac : a<c) (hcb : c<b)
    (hf : ∀ x∈Ioo a b,DifferentiableAt ℝ f x)
    (h0 : f c=v) (h1 : deriv f c=d) :
    ∀ x∈Ioi a,HasDerivAt (upperAffineSplice f c v d)
      (if x≤c then deriv f x else d) x := by
  intro x hx
  have hlin (r : ℝ) : HasDerivAt (fun y : ℝ => v+d*(y-c)) d r := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id r).sub_const c).const_mul d).const_add v
  rcases lt_trichotomy x c with hxc | hxc | hcx
  · rw [if_pos hxc.le]
    apply (hf x ⟨hx,hxc.trans hcb⟩).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxc] with y hy
    simp only [upperAffineSplice,if_pos hy.le]
  · subst x
    rw [if_pos le_rfl]
    have hfc : HasDerivAt f d c := by simpa only [h1] using (hf c ⟨hac,hcb⟩).hasDerivAt
    have hl : HasDerivWithinAt (upperAffineSplice f c v d) d (Iic c) c := by
      apply hfc.hasDerivWithinAt.congr
      · intro y hy
        have hle : y≤c := hy
        simp only [upperAffineSplice,if_pos hle]
      · simp only [upperAffineSplice,if_pos le_rfl]
    have hr : HasDerivWithinAt (upperAffineSplice f c v d) d (Ici c) c := by
      apply (hlin c).hasDerivWithinAt.congr
      · intro y hy
        rcases eq_or_lt_of_le hy with he | he
        · subst y
          simp only [upperAffineSplice,if_pos le_rfl,h0,sub_self,mul_zero,add_zero]
        · simp only [upperAffineSplice,if_neg (not_le.mpr he)]
      · simp only [upperAffineSplice,if_pos le_rfl,h0,sub_self,mul_zero,add_zero]
    have hu := hl.union hr
    have he : Iic c ∪ Ici c=univ := by
      ext y
      simp only [mem_union,mem_Iic,mem_Ici,mem_univ,iff_true]
      exact le_total y c
    rw [he] at hu
    simpa only [h1] using hasDerivWithinAt_univ.mp hu
  · rw [if_neg (not_le.mpr hcx)]
    apply (hlin x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hcx] with y hy
    simp only [upperAffineSplice,if_neg (not_le.mpr hy)]

private theorem upperAffineSplice_contDiffOn_two
    (f : ℝ → ℝ) (a b c v d : ℝ) (hac : a<c) (hcb : c<b)
    (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (h0 : f c=v) (h1 : deriv f c=d) (h2 : deriv (deriv f) c=0) :
    ContDiffOn ℝ 2 (upperAffineSplice f c v d) (Ioi a) := by
  classical
  have hfAt (x : ℝ) (hx : x∈Ioo a b) : ContDiffAt ℝ 2 f x :=
    hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hdiff (x : ℝ) (hx : x∈Ioo a b) : DifferentiableAt ℝ f x :=
    (hfAt x hx).differentiableAt (by norm_num)
  have hdiffD (x : ℝ) (hx : x∈Ioo a b) : DifferentiableAt ℝ (deriv f) x := by
    have H : ContDiffAt ℝ 1 (deriv f) x := (hfAt x hx).derivWithin (by norm_num)
    exact H.differentiableAt (by norm_num)
  let G := upperAffineSplice f c v d
  let D : ℝ → ℝ := fun x => if x≤c then deriv f x else d
  let E : ℝ → ℝ := fun x => if x≤c then deriv (deriv f) x else 0
  have hG (x : ℝ) (hx : x∈Ioi a) : HasDerivAt G (D x) x :=
    upperAffineSplice_hasDerivAt f a b c v d hac hcb hdiff h0 h1 x hx
  have hD (x : ℝ) (hx : x∈Ioi a) : HasDerivAt D (E x) x := by
    have H := upperAffineSplice_hasDerivAt (deriv f) a b c d 0 hac hcb hdiffD h1 h2 x hx
    have hfun : upperAffineSplice (deriv f) c d 0=D := by
      funext y
      simp [D,upperAffineSplice]
    rw [hfun] at H
    exact H
  have hE : ContinuousOn E (Ioi a) := by
    change ContinuousOn ((Iic c).piecewise (deriv (deriv f)) (fun _ => 0)) (Ioi a)
    apply ContinuousOn.piecewise
    · intro x hx
      have he : x=c := mem_singleton_iff.mp (frontier_Iic_subset c hx.2)
      subst x
      exact h2
    · intro x hx
      rw [closure_Iic] at hx
      have H : ContDiffAt ℝ 1 (deriv f) x :=
        (hfAt x ⟨hx.1,hx.2.trans_lt hcb⟩).derivWithin (by norm_num)
      have HH : ContDiffAt ℝ 0 (deriv (deriv f)) x := H.derivWithin (by norm_num)
      exact HH.continuousAt.continuousWithinAt
    · exact continuousOn_const
  have hDC1 : ContDiffOn ℝ 1 D (Ioi a) := by
    rw [show (1:WithTop ℕ∞)=0+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt,?_,?_⟩
    · intro hh
      norm_num at hh
    · rw [contDiffOn_zero]
      exact hE.congr (fun x hx => (hD x hx).deriv)
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (hG x hx).differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro hh
    norm_num at hh
  · exact hDC1.congr (fun x hx => (hG x hx).deriv)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
