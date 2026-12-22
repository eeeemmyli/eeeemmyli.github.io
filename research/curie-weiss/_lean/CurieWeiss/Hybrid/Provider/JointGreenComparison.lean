module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual

import CurieWeiss.Hybrid.Frozen.ActualProfilePair
import CurieWeiss.Hybrid.SymmetricConductance
import CurieWeiss.Hybrid.Frozen.ResidualUniformBounds
import CurieWeiss.Hybrid.Frozen.AdjustedResidualIdentity
import CurieWeiss.Hybrid.ResidualCalculus
import CurieWeiss.LatticeQuadrature
import CurieWeiss.AccumulatedMassAlgebra
import CurieWeiss.Canonical.Pilot.GaussianMoments
import CurieWeiss.Canonical.Pilot.StirlingMatching
import CurieWeiss.Canonical.Pilot.GreenPositivity
import CurieWeiss.Canonical.Pilot.Normalization
import CurieWeiss.Canonical.Pilot.LocalizationGeometry
import CurieWeiss.Canonical.Pilot.PhaseLocalization
import CurieWeiss.Canonical.Pilot.ActualProfileDerivativeBounds
import CurieWeiss.Canonical.Pilot.IntegratedProfileComparison
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max

import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison

open MeasureTheory Set

namespace CurieWeiss.Hybrid.Provider.JointGreenComparison
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
                                                                                
-- Suggested imports: CurieWeiss.Hybrid.Frozen.ActualProfilePair,
-- CurieWeiss.LatticeQuadrature, Mathlib.Analysis.SpecialFunctions.Sqrt,
-- Mathlib.Analysis.SpecialFunctions.Log.Deriv.
-- If reusing actual_saddle_profile_regularity, proof-only import its exact
-- lower-level module Canonical.Pilot.ActualProfileDerivativeBounds.

private theorem entropy_contDiffAt_two (β x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ 2 (CurieWeiss.entropyPotential β) x := by
  have hp : 1+x ≠ 0 := ne_of_gt (by linarith only [hx.1])
  have hm : 1-x ≠ 0 := ne_of_gt (by linarith only [hx.2])
  have hplus : ContDiffAt ℝ 2 (fun y:ℝ => 1+y) x := contDiffAt_const.add contDiffAt_id
  have hminus : ContDiffAt ℝ 2 (fun y:ℝ => 1-y) x := contDiffAt_const.sub contDiffAt_id
  change ContDiffAt ℝ 2 (fun y:ℝ =>
    ((1+y)*Real.log (1+y)+(1-y)*Real.log (1-y))/2-β*y^2/2) x
  exact (((hplus.mul (hplus.log hp)).add (hminus.mul (hminus.log hm))).div_const 2).sub
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 2)

private theorem entropy_contDiffOn_two (β:ℝ) :
    ContDiffOn ℝ 2 (CurieWeiss.entropyPotential β) (Ioo (-1:ℝ) 1) :=
  fun x hx => (entropy_contDiffAt_two β x hx).contDiffWithinAt

private theorem actual_uncut_well_contDiffAt (p : CurieWeiss.Physical.Parameters)
    (x:ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ 2 (fun y:ℝ => (Real.sqrt (1-y^2))⁻¹ *
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y-
        CurieWeiss.Physical.wellF p)))) x := by
  have hrad : 0 < 1-x^2 := by
    have hp : 0 < 1+x := by linarith only [hx.1]
    have hm : 0 < 1-x := by linarith only [hx.2]
    nlinarith only [mul_pos hp hm]
  have hpoly : ContDiffAt ℝ 2 (fun y:ℝ => 1-y^2) x :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hamp := (hpoly.sqrt hrad.ne').inv (Real.sqrt_pos.mpr hrad).ne'
  have hF := entropy_contDiffAt_two (CurieWeiss.Physical.beta p) x hx
  have hexp : ContDiffAt ℝ 2 (fun y:ℝ => Real.exp (-((p.N:ℝ)*
      (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y-CurieWeiss.Physical.wellF p)))) x :=
    Real.contDiff_exp.contDiffAt.comp x ((contDiffAt_const.mul (hF.sub contDiffAt_const)).neg)
  exact hamp.mul hexp

private theorem actual_uncut_well_contDiffOn (p : CurieWeiss.Physical.Parameters) :
    ContDiffOn ℝ 2 (fun y:ℝ => (Real.sqrt (1-y^2))⁻¹ *
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y-
        CurieWeiss.Physical.wellF p)))) (Ioo (-1:ℝ) 1) :=
  fun x hx => (actual_uncut_well_contDiffAt p x hx).contDiffWithinAt

-- Stronger than the v4 pointwise twice-differentiable clause: this gives the
-- continuous second derivative required by midpoint_grid_error_L1.
private theorem actual_uncut_well_quadrature_regular (p : CurieWeiss.Physical.Parameters)
    (a b:ℝ) (hJ : Icc a b ⊆ Ioo (-1:ℝ) 1) :
    let g : ℝ→ℝ := fun y => (Real.sqrt (1-y^2))⁻¹ *
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y-
        CurieWeiss.Physical.wellF p)))
    (∀ y∈Icc a b, HasDerivAt g (deriv g y) y) ∧
    (∀ y∈Icc a b, HasDerivAt (deriv g) (deriv (deriv g) y) y) ∧
    ContinuousOn (deriv (deriv g)) (Icc a b) := by
  intro g
  have hg : ContDiffOn ℝ 2 g (Ioo (-1:ℝ) 1) := actual_uncut_well_contDiffOn p
  have hd : ContDiffOn ℝ 1 (deriv g) (Ioo (-1:ℝ) 1) :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨?_,?_,(hd.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hJ⟩
  · intro y hy
    exact ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hJ hy))).differentiableAt (by norm_num)).hasDerivAt
  · intro y hy
    exact ((hd.contDiffAt (isOpen_Ioo.mem_nhds (hJ hy))).differentiableAt (by norm_num)).hasDerivAt

-- Exact actual objects; no cutoff and no default branch.
-- Closed cells overlap at endpoints only. Their centers are the original states.
private def completeWellIndices (p : CurieWeiss.Physical.Parameters) : Finset (CurieWeiss.Physical.State p) := by
  classical
  exact Finset.univ.filter (fun k => |CurieWeiss.Physical.position p k+CurieWeiss.Physical.s p| ≤
    Real.sqrt p.delta/4)

private def completeWellCell (p : CurieWeiss.Physical.Parameters)
    (k : CurieWeiss.Physical.State p) : Set ℝ :=
  Icc (CurieWeiss.Physical.position p k-CurieWeiss.Physical.h p/2)
    (CurieWeiss.Physical.position p k+CurieWeiss.Physical.h p/2)

private def completeWellRegion (p : CurieWeiss.Physical.Parameters) : Set ℝ :=
  ⋃ k∈completeWellIndices p, completeWellCell p k

-- The two elementary covering inequalities below are exact; e=h/2, r=sqrtδ.
private theorem complete_cell_halfmesh_small (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) :
    CurieWeiss.Physical.h p/2 ≤ Real.sqrt p.delta/1000 := by
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hmesh : 1/(p.N:ℝ) ≤ p.delta^2 :=
    (div_le_iff₀ hn).2 (by simpa only [CurieWeiss.Physical.K,mul_comm] using hK)
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrbd : Real.sqrt p.delta ≤ 1/10 := by nlinarith only [hr,hr2,p.delta_le]
  have hcub := pow_le_pow_left₀ hr hrbd 3
  norm_num at hcub
  have hmul := mul_le_mul_of_nonneg_right hcub hr
  have heq : p.delta^2=(Real.sqrt p.delta)^4 := by
    calc
      p.delta^2=((Real.sqrt p.delta)^2)^2 := congrArg (fun t : ℝ => t^2) hr2.symm
      _ = (Real.sqrt p.delta)^4 := by ring
  have hsmall : p.delta^2 ≤ Real.sqrt p.delta/1000 := by
    rw [heq]
    nlinarith only [hmul]
  have hh : CurieWeiss.Physical.h p/2=1/(p.N:ℝ) := by unfold CurieWeiss.Physical.h; ring
  rw [hh]
  exact hmesh.trans hsmall

private theorem selected_cell_outer (r e s c x:ℝ) (hr : 0 ≤ r)
    (he : e ≤ r/1000) (hc : |c+s| ≤ r/4) (hx : |x-c| ≤ e) :
    |x+s| ≤ r/3 := by
  have htri : |x+s| ≤ |x-c|+|c+s| := by
    calc
      _ = |(x-c)+(c+s)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith only [htri,hx,hc,he,hr]

private theorem inner_nearest_is_selected (r e s c x:ℝ) (hr : 0 ≤ r)
    (he : e ≤ r/1000) (hx : |x+s| ≤ r/8) (hc : |c-x| ≤ e) :
    |c+s| ≤ r/4 := by
  have htri : |c+s| ≤ |c-x|+|x+s| := by
    calc
      _ = |(c-x)+(x+s)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith only [htri,hx,hc,he,hr]

private theorem finite_grid_nearest_rounding (p : CurieWeiss.Physical.Parameters)
    (z:ℝ) (hz : z∈Icc (-1:ℝ) 1) (i : CurieWeiss.Physical.State p)
    (hi : ∀ j, |CurieWeiss.Physical.position p i-z| ≤ |CurieWeiss.Physical.position p j-z|) :
    |CurieWeiss.Physical.position p i-z| ≤ 1/(p.N:ℝ) := by
  have hN : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hq : (0:ℝ)<1/(p.N:ℝ) := one_div_pos.mpr hN
  have hiN : i.val ≤ p.N := Nat.le_of_lt_succ i.isLt
  have htwo : 2/(p.N:ℝ)=2*(1/(p.N:ℝ)) := by ring
  apply abs_le.mpr
  constructor
  · by_contra hbad
    have ht : CurieWeiss.Physical.position p i-z < -(1/(p.N:ℝ)) := lt_of_not_ge hbad
    have hi_lt : i.val < p.N := by
      by_contra hnot
      have hieq : i.val=p.N := by omega
      have hx : CurieWeiss.Physical.position p i=1 := by
        change 2*(i.val:ℝ)/(p.N:ℝ)-1=1
        rw [hieq,mul_div_cancel_right₀ _ hN.ne']
        norm_num
      rw [hx] at ht
      linarith only [ht,hz.2,hq]
    let j : CurieWeiss.Physical.State p := ⟨i.val+1,by omega⟩
    have hj : CurieWeiss.Physical.position p j-z =
        CurieWeiss.Physical.position p i-z+2/(p.N:ℝ) := by
      dsimp only [CurieWeiss.Physical.position,CurieWeiss.magnetization,j]
      rw [Nat.cast_add,Nat.cast_one]
      ring
    have hstrict : |CurieWeiss.Physical.position p j-z| < |CurieWeiss.Physical.position p i-z| := by
      have htneg : CurieWeiss.Physical.position p i-z<0 := by linarith only [ht,hq]
      rw [hj,htwo,abs_of_neg htneg]
      apply abs_lt.mpr
      constructor <;> linarith only [ht,hq]
    exact (not_lt_of_ge (hi j)) hstrict
  · by_contra hbad
    have ht : 1/(p.N:ℝ)<CurieWeiss.Physical.position p i-z := lt_of_not_ge hbad
    have hi_pos : 0 < i.val := by
      by_contra hnot
      have hieq : i.val=0 := by omega
      have hx : CurieWeiss.Physical.position p i= -1 := by
        simp only [CurieWeiss.Physical.position,CurieWeiss.magnetization,hieq,Nat.cast_zero,
          mul_zero,zero_div,zero_sub]
      rw [hx] at ht
      linarith only [ht,hz.1,hq]
    let j : CurieWeiss.Physical.State p := ⟨i.val-1,by omega⟩
    have hj : CurieWeiss.Physical.position p j-z =
        CurieWeiss.Physical.position p i-z-2/(p.N:ℝ) := by
      dsimp only [CurieWeiss.Physical.position,CurieWeiss.magnetization,j]
      rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
      ring
    have hstrict : |CurieWeiss.Physical.position p j-z| < |CurieWeiss.Physical.position p i-z| := by
      have htpos : 0<CurieWeiss.Physical.position p i-z := by linarith only [ht,hq]
      rw [hj,htwo,abs_of_pos htpos]
      apply abs_lt.mpr
      constructor <;> linarith only [ht,hq]
    exact (not_lt_of_ge (hi j)) hstrict

private theorem finite_grid_covers_physical (p : CurieWeiss.Physical.Parameters)
    (z:ℝ) (hz : z∈Icc (-1:ℝ) 1) :
    ∃ k : CurieWeiss.Physical.State p,
      |CurieWeiss.Physical.position p k-z| ≤ CurieWeiss.Physical.h p/2 := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image
    (Finset.univ : Finset (CurieWeiss.Physical.State p))
    (fun j=>|CurieWeiss.Physical.position p j-z|) Finset.univ_nonempty
  have hr := finite_grid_nearest_rounding p z hz k (fun j=>hk j (Finset.mem_univ j))
  refine ⟨k,?_⟩
  convert hr using 1 <;> unfold CurieWeiss.Physical.h <;> ring


                                                       
-- Assumes the exact private completeWellIndices, completeWellCell,
-- completeWellRegion and complete_cell_halfmesh_small of the earlier probe.
-- Suggested proof-only import Mathlib.Data.Finset.Max (for min'/max').

private theorem closed_cell_chain_mem (X : ℕ→ℝ) (hX : Monotone X)
    (i n : ℕ) (z : ℝ) :
    z∈Icc (X i) (X (i+n+1)) ↔
      ∃ k∈Finset.Ico i (i+n+1), z∈Icc (X k) (X (k+1)) := by
  induction n with
  | zero =>
    constructor
    · intro hz
      refine ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,?_⟩
      simpa only [Nat.add_zero] using hz
    · rintro ⟨k,hk,hz⟩
      have hk' := Finset.mem_Ico.mp hk
      have hki : k=i := by omega
      subst k
      simpa only [Nat.add_zero] using hz
  | succ n ih =>
    constructor
    · intro hz
      by_cases hcut : z≤X (i+n+1)
      · obtain ⟨k,hk,hcell⟩ := ih.mp ⟨hz.1,hcut⟩
        have hk' := Finset.mem_Ico.mp hk
        exact ⟨k,Finset.mem_Ico.mpr ⟨hk'.1,by omega⟩,hcell⟩
      · refine ⟨i+n+1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
        constructor
        · exact (lt_of_not_ge hcut).le
        · simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hz.2
    · rintro ⟨k,hk,hcell⟩
      have hk' := Finset.mem_Ico.mp hk
      exact ⟨(hX hk'.1).trans hcell.1,
        hcell.2.trans (hX (by omega))⟩

private theorem closed_cell_chain (X : ℕ→ℝ) (hX : Monotone X) (i n : ℕ) :
    Icc (X i) (X (i+n+1)) =
      ⋃ k∈Finset.Ico i (i+n+1), Icc (X k) (X (k+1)) := by
  ext z
  simpa only [Set.mem_iUnion,exists_prop] using closed_cell_chain_mem X hX i n z

private theorem completeWellIndices_mem_iff (p : CurieWeiss.Physical.Parameters)
    (k : CurieWeiss.Physical.State p) :
    k∈completeWellIndices p ↔
      |CurieWeiss.Physical.position p k+CurieWeiss.Physical.s p|≤Real.sqrt p.delta/4 := by
  classical
  simp only [completeWellIndices,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem completeWellIndices_nonempty (p : CurieWeiss.Physical.Parameters)
    (hK : 1≤CurieWeiss.Physical.K p) : (completeWellIndices p).Nonempty := by
  obtain ⟨i⟩ := CurieWeiss.Physical.initial_nonempty p
  have hr := Real.sqrt_nonneg p.delta
  have hhalf := complete_cell_halfmesh_small p hK
  have hh : CurieWeiss.Physical.h p/2=1/(p.N:ℝ) := by
    unfold CurieWeiss.Physical.h
    ring
  rw [hh] at hhalf
  refine ⟨i.val,(completeWellIndices_mem_iff p i.val).mpr ?_⟩
  have hround := CurieWeiss.Physical.initial_rounding p i
  linarith only [hround,hhalf,hr]

-- Generic convexity of the exact finite filter, valid for any three actual states.
private theorem completeWellIndices_between (p : CurieWeiss.Physical.Parameters)
    (a b k : CurieWeiss.Physical.State p)
    (ha : a∈completeWellIndices p) (hb : b∈completeWellIndices p)
    (hak : a≤k) (hkb : k≤b) : k∈completeWellIndices p := by
  have ha' := abs_le.mp ((completeWellIndices_mem_iff p a).mp ha)
  have hb' := abs_le.mp ((completeWellIndices_mem_iff p b).mp hb)
  have ham : CurieWeiss.Physical.position p a≤CurieWeiss.Physical.position p k :=
    CurieWeiss.magnetization_monotone p.N p.N_pos hak
  have hbm : CurieWeiss.Physical.position p k≤CurieWeiss.Physical.position p b :=
    CurieWeiss.magnetization_monotone p.N p.N_pos hkb
  apply (completeWellIndices_mem_iff p k).mpr
  apply abs_le.mpr
  constructor <;> linarith only [ha'.1,hb'.2,ham,hbm]

private theorem completeWellRegion_block (p : CurieWeiss.Physical.Parameters)
    (hK : 1≤CurieWeiss.Physical.K p) :
    ∃ lo hi : CurieWeiss.Physical.State p,
      lo∈completeWellIndices p ∧ hi∈completeWellIndices p ∧ lo≤hi ∧
      (∀ k, k∈completeWellIndices p ↔ lo≤k ∧ k≤hi) ∧
      completeWellRegion p =
        Icc (CurieWeiss.Physical.position p lo-CurieWeiss.Physical.h p/2)
          (CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2) := by
  classical
  let I := completeWellIndices p
  have hI : I.Nonempty := completeWellIndices_nonempty p hK
  let lo := I.min' hI
  let hi := I.max' hI
  have hlo : lo∈I := Finset.min'_mem I hI
  have hhi : hi∈I := Finset.max'_mem I hI
  have hlohi : lo≤hi := Finset.min'_le_max' I hI
  have hiff (k : CurieWeiss.Physical.State p) : k∈I ↔ lo≤k ∧ k≤hi := by
    constructor
    · intro hk
      exact ⟨I.min'_le k hk,I.le_max' k hk⟩
    · rintro ⟨hak,hkb⟩
      exact completeWellIndices_between p lo hi k hlo hhi hak hkb
  refine ⟨lo,hi,hlo,hhi,hlohi,hiff,?_⟩
  let X : ℕ→ℝ := fun k => CurieWeiss.magnetization p.N k-CurieWeiss.Physical.h p/2
  have hX : Monotone X := fun a b hab =>
    sub_le_sub_right (CurieWeiss.magnetization_monotone p.N p.N_pos hab) _
  have hright (k : CurieWeiss.Physical.State p) :
      X (k.val+1)=CurieWeiss.Physical.position p k+CurieWeiss.Physical.h p/2 := by
    have hstep := CurieWeiss.magnetization_step p.N k.val
    change CurieWeiss.magnetization p.N (k.val+1)-CurieWeiss.magnetization p.N k.val=
      CurieWeiss.Physical.h p at hstep
    dsimp only [X,CurieWeiss.Physical.position]
    linarith only [hstep]
  have hcell (k : CurieWeiss.Physical.State p) :
      completeWellCell p k=Icc (X k.val) (X (k.val+1)) := by
    change Icc (X k.val) (CurieWeiss.Physical.position p k+CurieWeiss.Physical.h p/2)=_
    rw [hright k]
  have hend : lo.val+(hi.val-lo.val)+1=hi.val+1 := by
    have hv : lo.val≤hi.val := hlohi
    omega
  have hchain : Icc (X lo.val) (X (hi.val+1))=
      ⋃ k∈Finset.Ico lo.val (hi.val+1),Icc (X k) (X (k+1)) := by
    simpa only [hend] using closed_cell_chain X hX lo.val (hi.val-lo.val)
  change completeWellRegion p=Icc (X lo.val)
    (CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2)
  rw [←hright hi,hchain]
  ext z
  simp only [completeWellRegion,Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨k,hk,hzk⟩
    have hkb := (hiff k).mp hk
    refine ⟨k.val,Finset.mem_Ico.mpr ⟨hkb.1,?_⟩,?_⟩
    · have hval : k.val≤hi.val := hkb.2
      omega
    · rw [←hcell k]
      exact hzk
  · rintro ⟨k,hk,hzk⟩
    have hk' := Finset.mem_Ico.mp hk
    have hkN : k<p.N+1 := by have hv:=hi.isLt; omega
    let j : CurieWeiss.Physical.State p := ⟨k,hkN⟩
    have hjI : j∈I := (hiff j).mpr ⟨hk'.1,by change k≤hi.val; omega⟩
    refine ⟨j,hjI,?_⟩
    rw [hcell j]
    exact hzk

-- Remaining whole-cell quadrature specialization: take X above, index bounds
-- lo.val and hi.val+1. Use completeWellRegion_block equality to identify the
-- physical interval exactly; no floor choice, midpoint truncation or cell loss.


private theorem well_window_mem (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ)
    (hx : |x+CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta/3) : x ∈ Ioo (-1:ℝ) 0 := by
  have hb := CurieWeiss.Physical.localization_root_rounding_bounds p hK
  have hr := Real.sqrt_pos.mpr p.delta_pos
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrs : Real.sqrt p.delta ≤ 1/10 := by nlinarith only [hr.le,hr2,p.delta_le]
  have hxa := abs_le.mp hx
  constructor <;> linarith only [hxa.1,hxa.2,hb.1,hb.2.1,hr,hrs]

private theorem completeWellRegion_outer (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ) (hx : x∈completeWellRegion p) :
    |x+CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta/3 := by
  simp only [completeWellRegion,Set.mem_iUnion,exists_prop] at hx
  obtain ⟨k,hk,hx⟩ := hx
  have hcx : |x-CurieWeiss.Physical.position p k| ≤ CurieWeiss.Physical.h p/2 := by
    apply abs_le.mpr
    constructor <;> linarith only [hx.1,hx.2]
  exact selected_cell_outer _ _ _ _ _ (Real.sqrt_nonneg p.delta)
    (complete_cell_halfmesh_small p hK) ((completeWellIndices_mem_iff p k).mp hk) hcx

private theorem completeWellRegion_inner (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) (x : ℝ)
    (hx : |x+CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta/8) : x∈completeWellRegion p := by
  have hr := Real.sqrt_nonneg p.delta
  have hwide : |x+CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta/3 := by linarith only [hx,hr]
  have hphys := well_window_mem p hK x hwide
  obtain ⟨k,hk⟩ := finite_grid_covers_physical p x ⟨hphys.1.le,hphys.2.le.trans (by norm_num)⟩
  have hsel := inner_nearest_is_selected _ _ _ _ _ hr
    (complete_cell_halfmesh_small p hK) hx hk
  have hkc := abs_le.mp hk
  simp only [completeWellRegion,Set.mem_iUnion,exists_prop]
  refine ⟨k,(completeWellIndices_mem_iff p k).mpr hsel,?_⟩
  change CurieWeiss.Physical.position p k-CurieWeiss.Physical.h p/2 ≤ x ∧
    x ≤ CurieWeiss.Physical.position p k+CurieWeiss.Physical.h p/2
  constructor <;> linarith only [hkc.1,hkc.2]

private theorem completeWellRegion_physical (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) : completeWellRegion p ⊆ Ioo (-1:ℝ) 1 := by
  intro x hx
  have hh := well_window_mem p hK x (completeWellRegion_outer p hK x hx)
  exact ⟨hh.1,hh.2.trans (by norm_num)⟩

private theorem actual_complete_well_midpoint_error (p : CurieWeiss.Physical.Parameters)
    (hK : 1 ≤ CurieWeiss.Physical.K p) :
    ∃ lo hi : CurieWeiss.Physical.State p,
      lo≤hi ∧
      completeWellRegion p = Icc (CurieWeiss.Physical.position p lo-CurieWeiss.Physical.h p/2)
        (CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2) ∧
      let g : ℝ→ℝ := fun y => (Real.sqrt (1-y^2))⁻¹ *
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y-
          CurieWeiss.Physical.wellF p)))
      |(∫ y in (CurieWeiss.Physical.position p lo-CurieWeiss.Physical.h p/2)..
          (CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2), g y) -
        CurieWeiss.Physical.h p * ∑ k∈Finset.Ico lo.val (hi.val+1),
          g (CurieWeiss.magnetization p.N k)| ≤
        (CurieWeiss.Physical.h p^2/8)*
        (∫ y in (CurieWeiss.Physical.position p lo-CurieWeiss.Physical.h p/2)..
          (CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2), |deriv (deriv g) y|) := by
  obtain ⟨lo,hi,hlo,hhi,hle,hiff,hQ⟩ := completeWellRegion_block p hK
  refine ⟨lo,hi,hle,hQ,?_⟩
  intro g
  let X : ℕ→ℝ := fun k => CurieWeiss.magnetization p.N k-CurieWeiss.Physical.h p/2
  have hX : Monotone X := fun a b hab =>
    sub_le_sub_right (CurieWeiss.magnetization_monotone p.N p.N_pos hab) _
  have he (k : ℕ) : X (k+1)=CurieWeiss.magnetization p.N k+CurieWeiss.Physical.h p/2 := by
    have hs := CurieWeiss.magnetization_step p.N k
    change CurieWeiss.magnetization p.N (k+1)-CurieWeiss.magnetization p.N k=CurieWeiss.Physical.h p at hs
    dsimp only [X]
    linarith only [hs]
  have hJ : Icc (X lo.val) (X (hi.val+1)) ⊆ Ioo (-1:ℝ) 1 := by
    rw [he hi.val]
    exact hQ ▸ completeWellRegion_physical p hK
  obtain ⟨hg,hdg,hddg⟩ := actual_uncut_well_quadrature_regular p (X lo.val) (X (hi.val+1)) hJ
  have hstep (k : ℕ) (hk : k∈Finset.Ico lo.val (hi.val+1)) : X (k+1)-X k=CurieWeiss.Physical.h p := by
    dsimp only [X]
    simpa only [sub_sub_sub_cancel_right,CurieWeiss.Physical.h] using CurieWeiss.magnetization_step p.N k
  have hmid (k : ℕ) : (X k + X (k+1))/2=CurieWeiss.magnetization p.N k := by
    rw [he k]
    dsimp only [X]
    ring
  have hres := CurieWeiss.midpoint_grid_error_L1 g (deriv g) (deriv (deriv g)) X lo.val
    (hi.val+1) (CurieWeiss.Physical.h p) (by have hv : lo.val ≤ hi.val := hle; omega)
    hX hstep hg hdg hddg
  simp_rw [hmid] at hres
  simpa only [he, X,CurieWeiss.Physical.position] using hres

private theorem actual_uncut_profile_L1 :
    ∃ D K0:ℝ, 0<D ∧ 1≤K0 ∧
    ∀ (p:CurieWeiss.Physical.Parameters) (i:CurieWeiss.Physical.Initial p),
      K0≤CurieWeiss.Physical.K p →
      let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
          CurieWeiss.Physical.wellF p)))
      let gS : ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
        Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
      IntegrableOn (fun x=>|deriv (deriv gW) x|) (completeWellRegion p) ∧
      (∫ x in completeWellRegion p, |deriv (deriv gW) x|) ≤ D/CurieWeiss.Physical.w p ∧
      IntervalIntegrable (fun x=>|deriv (deriv gS) x|) volume (CurieWeiss.Physical.position p i.val) 0 ∧
      (∫ x in CurieWeiss.Physical.position p i.val..0, |deriv (deriv gS) x|) ≤
        D/CurieWeiss.Physical.w p := by
  obtain ⟨C,c,K0,hC,hc,hK0,hpair⟩ := CurieWeiss.Hybrid.actual_profile_pair
  obtain ⟨M,hM,hmom⟩ := CurieWeiss.Physical.gaussian_moments_upto_four (c/2) (by positivity)
  let B:ℝ := 2*(1+8/c^2)
  have hB : 0<B := by dsimp only [B]; positivity
  refine ⟨C*B*M,K0,mul_pos (mul_pos hC hB) hM,hK0,?_⟩
  intro p i hp
  let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
      CurieWeiss.Physical.wellF p)))
  let gS : ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
  change IntegrableOn (fun x=>|deriv (deriv gW) x|) (completeWellRegion p) ∧
    (∫ x in completeWellRegion p, |deriv (deriv gW) x|) ≤ (C*B*M)/CurieWeiss.Physical.w p ∧
    IntervalIntegrable (fun x=>|deriv (deriv gS) x|) volume (CurieWeiss.Physical.position p i.val) 0 ∧
    (∫ x in CurieWeiss.Physical.position p i.val..0, |deriv (deriv gS) x|) ≤
      (C*B*M)/CurieWeiss.Physical.w p
  have hK : 1≤CurieWeiss.Physical.K p := hK0.trans hp
  have hw : 0<CurieWeiss.Physical.w p := CurieWeiss.Physical.w_pos p
  let G : ℝ→ℝ→ℝ := fun a x => (C*B/CurieWeiss.Physical.w p^2)*
    Real.exp (-(c/2)*(x-a)^2/CurieWeiss.Physical.w p^2)
  have hGnon (a x:ℝ) : 0≤G a x := by dsimp only [G]; positivity
  have hGint (a:ℝ) : Integrable (G a) := by
    obtain ⟨hint,_⟩ := hmom a (CurieWeiss.Physical.w p) hw 0 (by norm_num)
    simp only [pow_zero,one_mul] at hint
    exact hint.const_mul (C*B/CurieWeiss.Physical.w p^2)
  have hGtotal (a:ℝ) : (∫ x:ℝ,G a x)≤(C*B*M)/CurieWeiss.Physical.w p := by
    obtain ⟨hint,hbound⟩ := hmom a (CurieWeiss.Physical.w p) hw 0 (by norm_num)
    simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hint hbound
    dsimp only [G]
    rw [integral_const_mul]
    calc
      _ ≤ (C*B/CurieWeiss.Physical.w p^2)*(M*CurieWeiss.Physical.w p) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by field_simp [hw.ne']
  have hpoly (u:ℝ) : (1+u^2)*Real.exp (-c*u^2)≤B*Real.exp (-(c/2)*u^2) := by
    have h0 := CurieWeiss.Physical.gaussian_moment_pointwise_envelope c hc u 0 (by norm_num)
    have h2 := CurieWeiss.Physical.gaussian_moment_pointwise_envelope c hc u 2 (by norm_num)
    simp only [pow_zero,one_mul] at h0
    rw [sq_abs] at h2
    dsimp only [B]
    nlinarith only [h0,h2]
  -- This local algebra step is applied to the actual sealed derivative bounds below.
  have hpoint (a x v:ℝ)
      (hv:CurieWeiss.Physical.w p^2*|v|≤
        C*(1+((x-a)/CurieWeiss.Physical.w p)^2)*Real.exp (-c*((x-a)/CurieWeiss.Physical.w p)^2)) :
      |v|≤G a x := by
    have hpol := mul_le_mul_of_nonneg_left (hpoly ((x-a)/CurieWeiss.Physical.w p)) hC.le
    have hs : CurieWeiss.Physical.w p^2*|v|≤C*B*
        Real.exp (-(c/2)*((x-a)/CurieWeiss.Physical.w p)^2) := by
      nlinarith only [hv,hpol]
    dsimp only [G]
    have heq : -(c/2)*((x-a)/CurieWeiss.Physical.w p)^2 =
      -(c/2)*(x-a)^2/CurieWeiss.Physical.w p^2 := by rw [div_pow]; ring
    rw [heq] at hs
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hw)).2
    nlinarith only [hs]
  have hQcompact : IsCompact (completeWellRegion p) := by
    exact (completeWellIndices p).isCompact_biUnion (fun k _=>isCompact_Icc)
  have hQphysical : completeWellRegion p⊆Ioo (-1:ℝ) 1 := by
    intro x hx
    have hhalf := CurieWeiss.Hybrid.well_window_is_central p x (completeWellRegion_outer p hK x hx)
    have hh := abs_lt.mp hhalf
    constructor <;> linarith only [hh.1,hh.2]
  have hW2 : ContDiffOn ℝ 2 gW (Ioo (-1:ℝ) 1) := actual_uncut_well_contDiffOn p
  have hW1 : ContDiffOn ℝ 1 (deriv gW) (Ioo (-1:ℝ) 1) :=
    hW2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hWcont : ContinuousOn (fun x=>|deriv (deriv gW) x|) (completeWellRegion p) :=
    (hW1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).abs.mono hQphysical
  have hWint : IntegrableOn (fun x=>|deriv (deriv gW) x|) (completeWellRegion p) :=
    hWcont.integrableOn_compact (μ:=volume) hQcompact
  have hWbound (x:ℝ) (hx:x∈completeWellRegion p) :
      |deriv (deriv gW) x|≤G (-CurieWeiss.Physical.s p) x := by
    have hwindow := completeWellRegion_outer p hK x hx
    have hphys := CurieWeiss.Hybrid.well_window_is_physical p x hwindow
    let X : CurieWeiss.Hybrid.WellCoordinate p := ⟨⟨x,hphys⟩,hwindow⟩
    have hactual := ((hpair p i hp).1 X).2.2.2
    apply hpoint (-CurieWeiss.Physical.s p) x (deriv (deriv gW) x)
    simpa only [sub_neg_eq_add] using hactual
  have hWL1 : (∫ x in completeWellRegion p, |deriv (deriv gW) x|)≤
      (C*B*M)/CurieWeiss.Physical.w p := by
    calc
      _ ≤ ∫ x in completeWellRegion p,G (-CurieWeiss.Physical.s p) x :=
        setIntegral_mono_on hWint (hGint _).integrableOn hQcompact.measurableSet hWbound
      _ ≤ ∫ x:ℝ,G (-CurieWeiss.Physical.s p) x :=
        setIntegral_le_integral (hGint _) (Filter.Eventually.of_forall (hGnon _))
      _ ≤ _ := hGtotal _
  have hSreg := CurieWeiss.Physical.actual_saddle_profile_regularity p i hK
  have hSint : IntervalIntegrable (fun x=>|deriv (deriv gS) x|) volume
      (CurieWeiss.Physical.position p i.val) 0 := hSreg.2
  have hSbound (x:ℝ) (hx:x∈Icc (CurieWeiss.Physical.position p i.val) 0) :
      |deriv (deriv gS) x|≤G 0 x := by
    have hphys : x∈Icc (-1:ℝ) 1 :=
      ⟨(CurieWeiss.Physical.position_bounds p i.val).1.trans hx.1,hx.2.trans (by norm_num)⟩
    let X : CurieWeiss.Physical.Coordinate := ⟨x,hphys⟩
    have hactual := ((hpair p i hp).2 X hx).2.2.2
    apply hpoint 0 x (deriv (deriv gS) x)
    simpa only [sub_zero] using hactual
  have hpos : CurieWeiss.Physical.position p i.val≤0 :=
    (CurieWeiss.Physical.initial_position_neg p i hK).le
  have hSL1 : (∫ x in CurieWeiss.Physical.position p i.val..0,
      |deriv (deriv gS) x|)≤(C*B*M)/CurieWeiss.Physical.w p := by
    calc
      _ ≤ ∫ x in CurieWeiss.Physical.position p i.val..0,G 0 x :=
        intervalIntegral.integral_mono_on hpos hSint (hGint 0).intervalIntegrable hSbound
      _ ≤ ∫ x:ℝ,G 0 x := by
        rw [intervalIntegral.integral_of_le hpos]
        exact setIntegral_le_integral (hGint 0) (Filter.Eventually.of_forall (hGnon 0))
      _ ≤ _ := hGtotal 0
  exact ⟨hWint,hWL1,hSint,hSL1⟩

-- Source/API references checked read-only:
-- Frozen.ActualProfilePair.actual_profile_pair: exact actual uncut gW/gS bounds.
-- Canonical.Pilot.GaussianMoments: gaussian_moment_pointwise_envelope (m0,m2),
-- gaussian_moments_upto_four at c/2,m0; constants selected BEFORE p and i.
-- Midpoint integral costs: the bound is D/w for the exact completeWellRegion,
-- and separately the exact rounded saddle Icc(position i)0. No cutoff invoked.

/- UNCOMPILED PROOF PREPARATION ONLY. Root is sole compiler.
   Intended for Provider.JointGreenComparison after activation of the imports:
     CurieWeiss.Hybrid.SymmetricConductance
     CurieWeiss.Canonical.Pilot.StirlingMatching
   No old edge_stirling_* or midpoint_conductance_formula is applied.
   Source 350–362: the intermediate normalization retains the AVERAGE OF THE
   TWO ENDPOINT ENTROPIES. Replacing this by F(y_k) is the separate source363
   curvature step, deliberately not assumed or claimed here.
   All declarations below are private; a different source reviewer is required. -/

open CurieWeiss.Physical

private theorem symmetric_endpoint_amplitude_gap (n u v : ℝ) (hn : 0 < n)
    (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) (hmesh : v-u=2/n) :
    1/4 ≤ (1-u)*(1+v) ∧ (1-u)*(1+v) ≤ 4 ∧
      |Real.sqrt (1-u^2)*Real.sqrt (1-v^2)-(1-u)*(1+v)| ≤ 4/n := by
  let P := (1-u)*(1+v)
  let S := Real.sqrt (1-u^2)*Real.sqrt (1-v^2)
  have hub := abs_le.mp hu
  have hvb := abs_le.mp hv
  have hP : (1/4:ℝ) ≤ P := by
    have h := mul_le_mul
      (show (1/2:ℝ)≤1-u by linarith only [hub.2])
      (show (1/2:ℝ)≤1+v by linarith only [hvb.1])
      (by norm_num : (0:ℝ)≤1/2) (by linarith only [hub.2] : 0≤1-u)
    norm_num at h
    exact h
  have hP4 : P ≤ 4 := by
    have h := mul_le_mul
      (show 1-u≤2 by linarith only [hub.1])
      (show 1+v≤2 by linarith only [hvb.2])
      (by linarith only [hvb.1] : 0≤1+v) (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hru : 0 ≤ 1-u^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at h
    norm_num at h
    linarith only [h]
  have hrv : 0 ≤ 1-v^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at h
    norm_num at h
    linarith only [h]
  have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSsq : S^2=(1-u^2)*(1-v^2) := by
    dsimp only [S]
    rw [mul_pow,Real.sq_sqrt hru,Real.sq_sqrt hrv]
  have hdiff : P^2-S^2=2*P*(v-u) := by
    rw [hSsq]
    dsimp only [P]
    ring
  have hstep : 0 ≤ v-u := by rw [hmesh]; positivity
  have hsqnon : 0 ≤ P^2-S^2 := by rw [hdiff]; positivity
  have hPS : S ≤ P := by nlinarith only [hsqnon,hP0,hS0]
  have hgap : P-S ≤ 2*(v-u) := by
    have hnon := mul_nonneg (sub_nonneg.mpr hPS) hS0
    by_contra hbad
    have ht : 0 < P-S-2*(v-u) := sub_pos.mpr (lt_of_not_ge hbad)
    have hm := mul_pos hP0 ht
    nlinarith only [hdiff,hnon,hm]
  refine ⟨hP,hP4,?_⟩
  change |S-P| ≤ 4/n
  rw [abs_of_nonpos (sub_nonpos.mpr hPS)]
  calc
    -(S-P) = P-S := by ring
    _ ≤ 2*(v-u) := hgap
    _ = 4/n := by rw [hmesh]; ring

private theorem positive_pair_ratio_error (n C a b : ℝ)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hlarge : 2*C ≤ n)
    (ha : |a-1| ≤ C/n) (hb : |b-1| ≤ C/n) :
    1/4 ≤ a*b ∧ |a*b-1| ≤ (2*C+C^2)/n := by
  have hn0 : 0 < n := by linarith only [hn]
  have hhalf : C/n ≤ 1/2 := (div_le_iff₀ hn0).2 (by linarith only [hlarge])
  have ha0 : (1/2:ℝ) ≤ a := by linarith only [(abs_le.mp ha).1,hhalf]
  have hb0 : (1/2:ℝ) ≤ b := by linarith only [(abs_le.mp hb).1,hhalf]
  have hab0 : (1/4:ℝ) ≤ a*b := by
    have h := mul_le_mul ha0 hb0 (by norm_num : (0:ℝ)≤1/2)
      (by linarith only [ha0] : 0≤a)
    norm_num at h
    exact h
  have hninv : 1/n^2 ≤ 1/n :=
    one_div_le_one_div_of_le hn0 (by nlinarith only [hn] : n≤n^2)
  have hsq : (C/n)^2 ≤ C^2/n := by
    have h := mul_le_mul_of_nonneg_left hninv (sq_nonneg C)
    convert h using 1 <;> ring
  have haberr : |(a-1)*(b-1)| ≤ (C/n)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul ha hb (abs_nonneg _) (div_nonneg hC hn0.le)
  have hsplit : a*b-1=(a-1)+(b-1)+(a-1)*(b-1) := by ring
  refine ⟨hab0,?_⟩
  calc
    _ = |(a-1)+(b-1)+(a-1)*(b-1)| := by rw [hsplit]
    _ ≤ |a-1|+|b-1|+|(a-1)*(b-1)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C/n+C/n+(C/n)^2 := add_le_add (add_le_add ha hb) haberr
    _ ≤ C/n+C/n+C^2/n := add_le_add le_rfl hsq
    _ = (2*C+C^2)/n := by ring

private theorem normalized_symmetric_edge_error (n C u v a b r : ℝ)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hlarge : 2*C ≤ n)
    (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) (hmesh : v-u=2/n)
    (ha : |a-1| ≤ C/n) (hb : |b-1| ≤ C/n) (hr : 0 ≤ r)
    (hexact : r^2*((1-u)*(1+v))*a*b =
      Real.sqrt (1-u^2)*Real.sqrt (1-v^2)) :
    |r-1| ≤ (64*(1+C)^2)/n := by
  have hn0 : 0 < n := by linarith only [hn]
  let P := (1-u)*(1+v)
  let S := Real.sqrt (1-u^2)*Real.sqrt (1-v^2)
  obtain ⟨hP,hP4,hgap⟩ := symmetric_endpoint_amplitude_gap n u v hn0 hu hv hmesh
  obtain ⟨hab,herr⟩ := positive_pair_ratio_error n C a b hn hC hlarge ha hb
  have hP0 : 0 ≤ P := (show (0:ℝ)≤1/4 by norm_num).trans hP
  have hab0 : 0 ≤ a*b := (show (0:ℝ)≤1/4 by norm_num).trans hab
  have hden : (1/16:ℝ) ≤ P*(a*b) := by
    have h := mul_le_mul hP hab (by norm_num : (0:ℝ)≤1/4) hP0
    norm_num at h
    exact h
  have hnum : |S-P*(a*b)| ≤ (4+4*(2*C+C^2))/n := by
    have hs : S-P*(a*b)=(S-P)+P*(1-a*b) := by ring
    rw [hs]
    calc
      _ ≤ |S-P|+|P*(1-a*b)| := abs_add_le _ _
      _ = |S-P|+P*|a*b-1| := by
        rw [abs_mul,abs_of_nonneg hP0,abs_sub_comm 1 (a*b)]
      _ ≤ 4/n+4*((2*C+C^2)/n) :=
        add_le_add hgap (mul_le_mul hP4 herr (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hsquare : |r-1| ≤ |r^2-1| := by
    have he : r^2-1=(r-1)*(r+1) := by ring
    rw [he,abs_mul,abs_of_nonneg (by linarith only [hr] : 0≤r+1)]
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)≤r+1 by linarith only [hr])
      (abs_nonneg (r-1))
    simpa only [mul_one] using h
  have hprod : |r^2-1| * (P*(a*b))=|S-P*(a*b)| := by
    calc
      _ = |(r^2-1)*(P*(a*b))| := by
        rw [abs_mul,abs_of_nonneg (mul_nonneg hP0 hab0)]
      _ = _ := by
        congr 1
        calc
          _ = r^2*P*a*b-P*(a*b) := by ring
          _ = _ := by rw [hexact]
  have hbound : |r^2-1| ≤ (64*(1+C)^2)/n := by
    have h := mul_le_mul_of_nonneg_left hden (abs_nonneg (r^2-1))
    rw [hprod] at h
    have hh := h.trans hnum
    have ht := (le_div_iff₀ hn0).mp hh
    apply (le_div_iff₀ hn0).2
    nlinarith only [ht]
  exact hsquare.trans hbound

/-- Symmetric source350–362 matching, before the source363 midpoint-curvature
step. This is a relative O(1/N) estimate with uniform constants chosen before p.
Both endpoints are the actual adjacent states, with their exact finite shift. -/
private theorem symmetric_endpoint_stirling_matching :
    ∃ C K0 : ℝ, 0<C ∧ 1≤K0 ∧
      ∀ (p : Parameters) (k : Edge p), K0≤K p →
        |CurieWeiss.magnetization p.N k.val|≤1/2 →
        |CurieWeiss.magnetization p.N (k.val+1)|≤1/2 →
        |rho p k /
          ((p.N:ℝ)*h p*Real.cosh (beta p*CurieWeiss.edgeMidpoint p.N k.val)*
            Real.exp ((p.N:ℝ)*
              ((CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N k.val)+
                CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N (k.val+1)))/2)))
          -1| ≤ C/(p.N:ℝ) := by
  obtain ⟨C,hC,hstate⟩ := state_stirling_matching
  refine ⟨64*(1+C)^2,max 1 (2*C),by positivity,le_max_left _ _,?_⟩
  intro p k hK hu hv
  let ku : State p := ⟨k.val,by omega⟩
  let kv : State p := ⟨k.val+1,by omega⟩
  let n : ℝ := p.N
  let u := CurieWeiss.magnetization p.N k.val
  let v := CurieWeiss.magnetization p.N (k.val+1)
  let Ru := Real.sqrt (1-u^2)
  let Rv := Real.sqrt (1-v^2)
  let Fu := CurieWeiss.entropyPotential (beta p) u
  let Fv := CurieWeiss.entropyPotential (beta p) v
  let H := Real.cosh (beta p*CurieWeiss.edgeMidpoint p.N k.val)
  let J := Real.exp (n*((Fu+Fv)/2))
  let Du := h p*Ru⁻¹*Real.exp (-(n*Fu))
  let Dv := h p*Rv⁻¹*Real.exp (-(n*Fv))
  let a := omega p ku/Du
  let b := omega p kv/Dv
  let c0 := CurieWeiss.edgeConductance p.N k.val (beta p)
  let r := rho p k/(n*h p*H*J)
  have hn0 : 0<n := Nat.cast_pos.mpr p.N_pos
  have hn : 1 ≤ n := by
    change (1:ℝ) ≤ (p.N:ℝ)
    exact_mod_cast p.N_pos
  have hh : 0<h p := by dsimp only [h]; positivity
  have hcn : 0<Cnormal p := by
    dsimp only [Cnormal]
    exact mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr
      (div_pos (by norm_num) (mul_pos Real.pi_pos hn0)))
  have hRu : 0<Ru := by
    apply Real.sqrt_pos.mpr
    have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hs
    norm_num at hs
    linarith only [hs]
  have hRv : 0<Rv := by
    apply Real.sqrt_pos.mpr
    have hs := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at hs
    norm_num at hs
    linarith only [hs]
  have hH : 0<H := Real.cosh_pos _
  have hJ : 0<J := Real.exp_pos _
  have hc0 : 0<c0 := CurieWeiss.edgeConductance_pos p.N k.val (beta p) k.isLt
  have hDu : 0<Du := by dsimp only [Du]; positivity
  have hDv : 0<Dv := by dsimp only [Dv]; positivity
  have ha : |a-1|≤C/n := (hstate p ku hu).2
  have hb : |b-1|≤C/n := (hstate p kv hv).2
  have hd1 : p.delta≤1 := p.delta_le.trans (by norm_num)
  have hd2 : p.delta^2≤1 := by nlinarith only [p.delta_pos,hd1]
  have hKn : K p≤n := by
    exact (mul_le_mul_of_nonneg_left hd2 hn0.le).trans_eq (mul_one n)
  have hlarge : 2*C≤n := ((le_max_right 1 (2*C)).trans hK).trans hKn
  have hmesh : v-u=2/n := by
    dsimp only [v,u,CurieWeiss.magnetization,n]
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have hnh : n*h p=2 := by
    dsimp only [h,n]
    field_simp [ne_of_gt (Nat.cast_pos.mpr p.N_pos : (0:ℝ)<p.N)]
  have hwu : CurieWeiss.stateWeight p.N k.val (beta p)=
      Cnormal p*Ru⁻¹*Real.exp (-(n*Fu))*a := by
    have hx : a*Du=omega p ku := div_mul_cancel₀ _ hDu.ne'
    change a*Du=(h p/Cnormal p)*CurieWeiss.stateWeight p.N k.val (beta p) at hx
    dsimp only [Du] at hx
    field_simp [hh.ne',hcn.ne',hRu.ne'] at hx ⊢
    nlinarith only [hx]
  have hwv : CurieWeiss.stateWeight p.N (k.val+1) (beta p)=
      Cnormal p*Rv⁻¹*Real.exp (-(n*Fv))*b := by
    have hx : b*Dv=omega p kv := div_mul_cancel₀ _ hDv.ne'
    change b*Dv=(h p/Cnormal p)*CurieWeiss.stateWeight p.N (k.val+1) (beta p) at hx
    dsimp only [Dv] at hx
    field_simp [hh.ne',hcn.ne',hRv.ne'] at hx ⊢
    nlinarith only [hx]
  have hc2 : c0^2=
      (CurieWeiss.stateWeight p.N k.val (beta p)*CurieWeiss.stateWeight p.N (k.val+1) (beta p))*
        (CurieWeiss.upwardRate p.N k.val (beta p)*CurieWeiss.downwardRate p.N (k.val+1) (beta p)) := by
    have hs := CurieWeiss.Hybrid.edge_conductance_symmetric p k
    change c0=_ at hs
    rw [hs,mul_pow,Real.sq_sqrt
      (mul_pos (CurieWeiss.stateWeight_pos p.N k.val (beta p) k.isLt.le)
        (CurieWeiss.stateWeight_pos p.N (k.val+1) (beta p) (by omega))).le,
      Real.sq_sqrt (mul_pos (CurieWeiss.upwardRate_pos p.N k.val (beta p) k.isLt)
        (CurieWeiss.downwardRate_pos p.N (k.val+1) (beta p) (by omega))).le]
  have hrates : CurieWeiss.upwardRate p.N k.val (beta p)*
      CurieWeiss.downwardRate p.N (k.val+1) (beta p)=n^2*((1-u)*(1+v))/(16*H^2) := by
    have hs := CurieWeiss.Hybrid.edge_rate_product_sqrt p k
    have hs2 := congrArg (fun z : ℝ => z^2) hs
    rw [Real.sq_sqrt (mul_pos (CurieWeiss.upwardRate_pos p.N k.val (beta p) k.isLt)
      (CurieWeiss.downwardRate_pos p.N (k.val+1) (beta p) (by omega))).le] at hs2
    change _=(n*Real.sqrt ((1-u)*(1+v))/(4*H))^2 at hs2
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt
      (mul_nonneg (by linarith only [(abs_le.mp hu).2] : 0≤1-u)
        (by linarith only [(abs_le.mp hv).1] : 0≤1+v))] at hs2
    convert hs2 using 1 <;> norm_num
  have hExp : Real.exp (-(n*Fu))*Real.exp (-(n*Fv))*J^2=1 := by
    dsimp only [J]
    rw [pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hshape : (c0*H*J)^2*Ru*Rv=(Cnormal p*n/4)^2*((1-u)*(1+v))*a*b := by
    calc
      _ = ((Cnormal p*n/4)^2*((1-u)*(1+v))*a*b)*
          (Real.exp (-(n*Fu))*Real.exp (-(n*Fv))*J^2) := by
        rw [mul_pow,mul_pow,hc2,hwu,hwv,hrates]
        field_simp [hRu.ne',hRv.ne',hH.ne']
        ring
      _ = _ := by rw [hExp]; ring
  have hrdef : r*(c0*H*J)=Cnormal p*n/4 := by
    change ((Cnormal p/(2/n)*c0⁻¹)/(n*(2/n)*H*J))*(c0*H*J)=_
    field_simp [hc0.ne',hH.ne',hJ.ne',hn0.ne']
    ring
  have hs0 : Cnormal p*n/4 ≠ 0 := by positivity
  have hexact : r^2*((1-u)*(1+v))*a*b=Ru*Rv := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
    calc
      _ = r^2*((Cnormal p*n/4)^2*((1-u)*(1+v))*a*b) := by ring
      _ = r^2*((c0*H*J)^2*Ru*Rv) := by rw [hshape]
      _ = (r*(c0*H*J))^2*Ru*Rv := by ring
      _ = _ := by rw [hrdef]; ring
  have hr0 : 0≤r := by
    change 0≤(Cnormal p/h p*c0⁻¹)/(n*h p*H*J)
    positivity
  exact normalized_symmetric_edge_error n C u v a b r hn hC.le hlarge hu hv hmesh ha hb hr0 hexact


private theorem actual_uncut_saddle_contDiffOn (p : CurieWeiss.Physical.Parameters) :
    ContDiffOn ℝ 2 (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p*y)*
      Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y))
      (Ioo (-1:ℝ) 1) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  exact ((contDiffAt_const.mul contDiffAt_id).cosh).mul
    (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul
      (entropy_contDiffAt_two (CurieWeiss.Physical.beta p) x hx)))

private theorem actual_saddle_midpoint_error (p : CurieWeiss.Physical.Parameters)
    (i : CurieWeiss.Physical.Initial p) (hK : 1 ≤ CurieWeiss.Physical.K p) :
    let g : ℝ→ℝ := fun y => Real.cosh (CurieWeiss.Physical.beta p*y)*
      Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y)
    |(∫ y in CurieWeiss.Physical.position p i.val..0, g y) -
      CurieWeiss.Physical.h p * ∑ k∈Finset.Ico i.val.val (p.N/2),
        g (CurieWeiss.edgeMidpoint p.N k)| ≤
      (CurieWeiss.Physical.h p^2/8)*
        (∫ y in CurieWeiss.Physical.position p i.val..0, |deriv (deriv g) y|) := by
  intro g
  have hwindow : Icc (CurieWeiss.Physical.position p i.val) 0 ⊆ Ioo (-1:ℝ) 1 := by
    intro x hx
    have hi := (CurieWeiss.Physical.initial_position_sqrt_bounds p hK i).1
    have hr := Real.sqrt_nonneg p.delta
    have hr2 := Real.sq_sqrt p.delta_pos.le
    have hrs : Real.sqrt p.delta ≤ 1/10 := by nlinarith only [hr,hr2,p.delta_le]
    have hia := (abs_le.mp hi).1
    constructor <;> linarith only [hia,hx.1,hx.2,hrs]
  have hg : ContDiffOn ℝ 2 g (Ioo (-1:ℝ) 1) := actual_uncut_saddle_contDiffOn p
  have hd : ContDiffOn ℝ 1 (deriv g) (Ioo (-1:ℝ) 1) :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hG : ∀ x ∈ Icc (CurieWeiss.Physical.position p i.val) 0, HasDerivAt g (deriv g x) x := by
    intro x hx
    exact ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hwindow hx))).differentiableAt (by norm_num)).hasDerivAt
  have hD : ∀ x ∈ Icc (CurieWeiss.Physical.position p i.val) 0, HasDerivAt (deriv g) (deriv (deriv g) x) x := by
    intro x hx
    exact ((hd.contDiffAt (isOpen_Ioo.mem_nhds (hwindow hx))).differentiableAt (by norm_num)).hasDerivAt
  have hDD : ContinuousOn (deriv (deriv g)) (Icc (CurieWeiss.Physical.position p i.val) 0) :=
    (hd.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hwindow
  have hi := CurieWeiss.Physical.initial_lt_b p i hK
  have he := CurieWeiss.curieWeiss_midpoint_error_L1 g (deriv g) (deriv (deriv g)) p.N i.val.val
    p.N_pos p.N_even (Nat.le_of_lt hi) hG hD hDD
  dsimp only [CurieWeiss.Physical.position]
  convert he using 1 <;> unfold CurieWeiss.Physical.h <;> ring

/- UNCOMPILED INSERTION CANDIDATES ONLY. No compiler or production edits.
   Source363: genuine curvature estimate on the exact adjacent endpoints.
   Uses actual entropy derivative/artanh derivative and convex mean-value bounds.
   No old edge-comparison or DiscreteComparison result is used. -/

open CurieWeiss.Physical

private theorem central_entropy_slope_lipschitz (p : Parameters) (a b : ℝ)
    (ha : |a|≤1/2) (hb : |b|≤1/2) :
    |CurieWeiss.thermodynamicSlope (beta p) b-
      CurieWeiss.thermodynamicSlope (beta p) a|≤2*|b-a| := by
  let S := Icc (-1/2:ℝ) (1/2)
  have hβ0 : 0≤beta p := by dsimp only [beta]; linarith only [p.delta_pos]
  have hβ2 : beta p≤2 := by dsimp only [beta]; linarith only [p.delta_le]
  have hlocal (y : ℝ) (hy : y∈S) :
      y∈Ioo (-1:ℝ) 1 ∧ |1/(1-y^2)-beta p|≤2 := by
    have hyhalf : |y| ≤ 1/2 := abs_le.mpr ⟨by linarith only [hy.1],hy.2⟩
    have hy2 : y^2≤1/4 := by
      have h := pow_le_pow_left₀ (abs_nonneg y) hyhalf 2
      rw [sq_abs] at h
      norm_num at h
      exact h
    have hden : 0<1-y^2 := by linarith only [hy2]
    have hinv0 : 0≤1/(1-y^2) := (one_div_pos.mpr hden).le
    have hinv2 : 1/(1-y^2)≤2 :=
      (div_le_iff₀ hden).2 (by linarith only [hy2])
    refine ⟨⟨by linarith only [hy.1],by linarith only [hy.2]⟩,abs_le.mpr ?_⟩
    constructor <;> linarith only [hinv0,hinv2,hβ0,hβ2]
  have hd (y : ℝ) (hy : y∈S) :
      HasDerivWithinAt (CurieWeiss.thermodynamicSlope (beta p))
        (1/(1-y^2)-beta p) S y := by
    convert ((CurieWeiss.hasDerivAt_artanh_exact y (hlocal y hy).1).sub
      ((hasDerivAt_id y).const_mul (beta p))).hasDerivWithinAt using 1
    · rfl
    · simp only [mul_one]
  have hnorm (y : ℝ) (hy : y∈S) : ‖1/(1-y^2)-beta p‖≤2 := by
    simpa only [Real.norm_eq_abs] using (hlocal y hy).2
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm
      (convex_Icc _ _)
      (show a∈S from ⟨by linarith only [(abs_le.mp ha).1],(abs_le.mp ha).2⟩)
      (show b∈S from ⟨by linarith only [(abs_le.mp hb).1],(abs_le.mp hb).2⟩)

private theorem central_entropy_midpoint_scaled (p : Parameters) (u v m : ℝ)
    (hu : |u|≤1/2) (hv : |v|≤1/2)
    (hmesh : v-u=2/(p.N:ℝ)) (hmid : m=(u+v)/2) :
    |(p.N:ℝ)*((CurieWeiss.entropyPotential (beta p) u+
      CurieWeiss.entropyPotential (beta p) v)/2-
        CurieWeiss.entropyPotential (beta p) m)|≤2/(p.N:ℝ) := by
  let n : ℝ := p.N
  let F := CurieWeiss.entropyPotential (beta p)
  let f := CurieWeiss.thermodynamicSlope (beta p)
  let G : ℝ→ℝ := fun t => F t-F m-f m*(t-m)
  let S := Icc u v
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  change v-u=2/n at hmesh
  have hstep : 0≤v-u := by rw [hmesh]; positivity
  have huv : u≤v := sub_nonneg.mp hstep
  have hm : m∈S := by constructor <;> nlinarith only [hmid,huv]
  have hyhalf (y : ℝ) (hy : y∈S) : |y|≤1/2 :=
    abs_le.mpr ⟨(abs_le.mp hu).1.trans hy.1,hy.2.trans (abs_le.mp hv).2⟩
  have hmhalf : |m|≤1/2 := hyhalf m hm
  have hdist (y : ℝ) (hy : y∈S) : |y-m|≤1/n := by
    apply abs_le.mpr
    have hmsh : v-u=2*(1/n) := by simpa only [div_eq_mul_inv,one_mul] using hmesh
    constructor <;> linarith only [hy.1,hy.2,hmid,hmsh]
  have hmem (y : ℝ) (hy : y∈S) : y∈Ioo (-1:ℝ) 1 := by
    have h := abs_le.mp (hyhalf y hy)
    constructor <;> linarith only [h.1,h.2]
  have hd (y : ℝ) (hy : y∈S) : HasDerivWithinAt G (f y-f m) S y := by
    convert (((CurieWeiss.hasDerivAt_entropyPotential (beta p) y (hmem y hy)).sub_const
      (F m)).sub (((hasDerivAt_id y).sub_const m).const_mul (f m))).hasDerivWithinAt using 1
    · rfl
    · simp only [mul_one,f]
  have hnorm (y : ℝ) (hy : y∈S) : ‖f y-f m‖≤2/n := by
    have h := (central_entropy_slope_lipschitz p m y hmhalf (hyhalf y hy)).trans
      (mul_le_mul_of_nonneg_left (hdist y hy) (by norm_num : (0:ℝ)≤2))
    simpa only [Real.norm_eq_abs,mul_one_div] using h
  have hGm : G m=0 := by simp only [G,sub_self,mul_zero,sub_zero]
  have hGu := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm
    (convex_Icc _ _) hm (show u∈S from ⟨le_rfl,huv⟩)
  have hGv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm
    (convex_Icc _ _) hm (show v∈S from ⟨huv,le_rfl⟩)
  have hGu' : |G u|≤2/n^2 := by
    have h := hGu.trans (mul_le_mul_of_nonneg_left
      (hdist u ⟨le_rfl,huv⟩) (div_nonneg (by norm_num) hn.le))
    have hh : |G u|≤(2/n)*(1/n) := by
      simpa only [Real.norm_eq_abs,hGm,sub_zero] using h
    exact hh.trans_eq (by field_simp [hn.ne'] <;> ring)
  have hGv' : |G v|≤2/n^2 := by
    have h := hGv.trans (mul_le_mul_of_nonneg_left
      (hdist v ⟨huv,le_rfl⟩) (div_nonneg (by norm_num) hn.le))
    have hh : |G v|≤(2/n)*(1/n) := by
      simpa only [Real.norm_eq_abs,hGm,sub_zero] using h
    exact hh.trans_eq (by field_simp [hn.ne'] <;> ring)
  have hcancel : (F u+F v)/2-F m=(G u+G v)/2 := by
    dsimp only [G]
    rw [hmid]
    ring
  have havg : |(F u+F v)/2-F m|≤2/n^2 := by
    rw [hcancel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := (abs_add_le (G u) (G v)).trans (add_le_add hGu' hGv')
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    nlinarith only [h]
  change |n*((F u+F v)/2-F m)|≤2/n
  rw [abs_mul,abs_of_pos hn]
  calc
    _ ≤ n*(2/n^2) := mul_le_mul_of_nonneg_left havg hn.le
    _ = _ := by field_simp [hn.ne']

private theorem actual_edge_midpoint_entropy (p : Parameters) (k : Edge p)
    (hu : |CurieWeiss.magnetization p.N k.val|≤1/2)
    (hv : |CurieWeiss.magnetization p.N (k.val+1)|≤1/2) :
    |(p.N:ℝ)*((CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N k.val)+
      CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N (k.val+1)))/2-
        CurieWeiss.entropyPotential (beta p) (CurieWeiss.edgeMidpoint p.N k.val))|≤
          2/(p.N:ℝ) := by
  apply central_entropy_midpoint_scaled p _ _ _ hu hv
  · unfold CurieWeiss.magnetization
    rw [Nat.cast_add,Nat.cast_one]
    ring
  · unfold CurieWeiss.edgeMidpoint CurieWeiss.magnetization
    rw [Nat.cast_add,Nat.cast_one]
    ring

private theorem actual_edge_midpoint_exp_error (p : Parameters) (k : Edge p)
    (hu : |CurieWeiss.magnetization p.N k.val|≤1/2)
    (hv : |CurieWeiss.magnetization p.N (k.val+1)|≤1/2) :
    let e := (p.N:ℝ)*
      ((CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N k.val)+
        CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N (k.val+1)))/2-
          CurieWeiss.entropyPotential (beta p) (CurieWeiss.edgeMidpoint p.N k.val))
    |Real.exp e-1|≤4/(p.N:ℝ) ∧ Real.exp e≤Real.exp 1 := by
  intro e
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hnN : 2 ≤ p.N := by
    have hp := p.N_pos
    rcases p.N_even with ⟨j,hj⟩
    omega
  have hn2 : (2:ℝ)≤p.N := by exact_mod_cast hnN
  have he : |e|≤2/(p.N:ℝ) := actual_edge_midpoint_entropy p k hu hv
  have he1 : |e|≤1 := he.trans ((div_le_one hn).2 hn2)
  refine ⟨?_,Real.exp_le_exp.mpr ((le_abs_self e).trans he1)⟩
  exact (Real.abs_exp_sub_one_le he1).trans
    (by convert mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2) using 1 <;> ring)

/-- Source366 pointwise edge matching obtained from the NEW symmetric endpoint
matching plus the proved midpoint curvature step; no old edge theorem applied. -/
private theorem symmetric_midpoint_stirling_matching :
    ∃ C K0 : ℝ, 0<C ∧ 1≤K0 ∧
      ∀ (p : Parameters) (k : Edge p), K0≤K p →
        |CurieWeiss.magnetization p.N k.val|≤1/2 →
        |CurieWeiss.magnetization p.N (k.val+1)|≤1/2 →
        |rho p k/
          ((p.N:ℝ)*h p*Real.cosh (beta p*CurieWeiss.edgeMidpoint p.N k.val)*
            Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p)
              (CurieWeiss.edgeMidpoint p.N k.val)))-1|≤C/(p.N:ℝ) := by
  obtain ⟨C,K0,hC,hK0,hend⟩ := symmetric_endpoint_stirling_matching
  refine ⟨C*Real.exp 1+4,K0,by positivity,hK0,?_⟩
  intro p k hK hu hv
  let n : ℝ := p.N
  let H := Real.cosh (beta p*CurieWeiss.edgeMidpoint p.N k.val)
  let a := n*((CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N k.val)+
    CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N (k.val+1)))/2)
  let b := n*CurieWeiss.entropyPotential (beta p) (CurieWeiss.edgeMidpoint p.N k.val)
  let e := a-b
  let R := rho p k/(n*h p*H*Real.exp a)
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hh : 0<h p := by dsimp only [h]; positivity
  have hH : 0<H := Real.cosh_pos _
  have hR : |R-1|≤C/n := hend p k hK hu hv
  have he : |Real.exp e-1|≤4/n ∧ Real.exp e≤Real.exp 1 := by
    have hx := actual_edge_midpoint_exp_error p k hu hv
    have heq : e=n*((CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N k.val)+
      CurieWeiss.entropyPotential (beta p) (CurieWeiss.magnetization p.N (k.val+1)))/2-
        CurieWeiss.entropyPotential (beta p) (CurieWeiss.edgeMidpoint p.N k.val)) := by
      dsimp only [e,a,b]
      ring
    rw [heq]
    exact hx
  have hexp : Real.exp a=Real.exp b*Real.exp e := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [e]
    ring
  have hratio : rho p k/(n*h p*H*Real.exp b)=R*Real.exp e := by
    dsimp only [R]
    rw [hexp]
    field_simp [hn.ne',hh.ne',hH.ne',Real.exp_ne_zero b,Real.exp_ne_zero e]
  change |rho p k/(n*h p*H*Real.exp b)-1|≤(C*Real.exp 1+4)/n
  rw [hratio]
  have hsplit : R*Real.exp e-1=(R-1)*Real.exp e+(Real.exp e-1) := by ring
  rw [hsplit]
  calc
    _ ≤ |(R-1)*Real.exp e|+|Real.exp e-1| := abs_add_le _ _
    _ = |R-1| * Real.exp e+|Real.exp e-1| := by
      rw [abs_mul,abs_of_pos (Real.exp_pos e)]
    _ ≤ (C/n)*Real.exp 1+4/n := add_le_add
      (mul_le_mul hR he.2 (Real.exp_pos _).le (div_nonneg hC.le hn.le)) he.1
    _ = _ := by ring

                                                                  
-- Root sole compiler; no production edit. Exact source cw-quadrature385–390.
-- The functions below are raw real extensions of the exact sealed definitions;
-- their values are never altered outside the integration domains.

private theorem actual_profile_difference_L1 :
    ∃ D K0:ℝ, 0<D ∧ 1≤K0 ∧
    ∀ (p:CurieWeiss.Physical.Parameters) (i:CurieWeiss.Physical.Initial p),
      K0≤CurieWeiss.Physical.K p →
      let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
          CurieWeiss.Physical.wellF p)))
      let dW : ℝ→ℝ := fun x => Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellU p)*
        (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x)⁻¹ *
        Real.exp (-((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x))
      let gS : ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
        Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
      let dS : ℝ→ℝ := fun x =>
        Real.exp ((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x)
      IntegrableOn (fun x=>|dW x-gW x|) (completeWellRegion p) ∧
      (∫ x in completeWellRegion p, |dW x-gW x|) ≤ D*CurieWeiss.Physical.w p/(p.N:ℝ) ∧
      IntervalIntegrable (fun x=>|dS x-gS x|) volume (CurieWeiss.Physical.position p i.val) 0 ∧
      (∫ x in CurieWeiss.Physical.position p i.val..0, |dS x-gS x|) ≤
        D*CurieWeiss.Physical.w p/(p.N:ℝ) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hpair⟩ := CurieWeiss.Hybrid.actual_profile_pair
  obtain ⟨M,hM,hmom⟩ := CurieWeiss.Physical.gaussian_moments_upto_four (c/2) (by positivity)
  let B:ℝ := 2*(1+8/c^2)
  have hB : 0<B := by dsimp only [B]; positivity
  refine ⟨C*B*M,K0,mul_pos (mul_pos hC hB) hM,hK0,?_⟩
  intro p i hp
  let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
      CurieWeiss.Physical.wellF p)))
  let dW : ℝ→ℝ := fun x => Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellU p)*
    (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x)⁻¹ *
    Real.exp (-((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x))
  let gS : ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
  let dS : ℝ→ℝ := fun x =>
    Real.exp ((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x)
  change IntegrableOn (fun x=>|dW x-gW x|) (completeWellRegion p) ∧
    (∫ x in completeWellRegion p, |dW x-gW x|)≤(C*B*M)*CurieWeiss.Physical.w p/(p.N:ℝ) ∧
    IntervalIntegrable (fun x=>|dS x-gS x|) volume (CurieWeiss.Physical.position p i.val) 0 ∧
    (∫ x in CurieWeiss.Physical.position p i.val..0, |dS x-gS x|)≤
      (C*B*M)*CurieWeiss.Physical.w p/(p.N:ℝ)
  have hK : 1≤CurieWeiss.Physical.K p := hK0.trans hp
  have hw : 0<CurieWeiss.Physical.w p := CurieWeiss.Physical.w_pos p
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  let G : ℝ→ℝ→ℝ := fun a x => (C*B/(p.N:ℝ))*
    Real.exp (-(c/2)*(x-a)^2/CurieWeiss.Physical.w p^2)
  have hGnon (a x:ℝ) : 0≤G a x := by dsimp only [G]; positivity
  have hGint (a:ℝ) : Integrable (G a) := by
    obtain ⟨hint,_⟩ := hmom a (CurieWeiss.Physical.w p) hw 0 (by norm_num)
    simp only [pow_zero,one_mul] at hint
    exact hint.const_mul (C*B/(p.N:ℝ))
  have hGtotal (a:ℝ) : (∫ x:ℝ,G a x)≤(C*B*M)*CurieWeiss.Physical.w p/(p.N:ℝ) := by
    obtain ⟨hint,hbound⟩ := hmom a (CurieWeiss.Physical.w p) hw 0 (by norm_num)
    simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hint hbound
    dsimp only [G]
    rw [integral_const_mul]
    calc
      _ ≤ (C*B/(p.N:ℝ))*(M*CurieWeiss.Physical.w p) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
  have hpoly (u:ℝ) : (1+u^4)*Real.exp (-c*u^2)≤B*Real.exp (-(c/2)*u^2) := by
    have h0 := CurieWeiss.Physical.gaussian_moment_pointwise_envelope c hc u 0 (by norm_num)
    have h4 := CurieWeiss.Physical.gaussian_moment_pointwise_envelope c hc u 4 (by norm_num)
    simp only [pow_zero,one_mul] at h0
    have habs4 : |u|^4=u^4 := by
      calc
        _ = (|u|^2)^2 := by ring
        _ = (u^2)^2 := by rw [sq_abs]
        _ = u^4 := by ring
    rw [habs4] at h4
    dsimp only [B]
    nlinarith only [h0,h4]
  have hpoint (a x v:ℝ)
      (hv:|v|≤C/(p.N:ℝ)*(1+((x-a)/CurieWeiss.Physical.w p)^4)*
        Real.exp (-c*((x-a)/CurieWeiss.Physical.w p)^2)) : |v|≤G a x := by
    have hpol := mul_le_mul_of_nonneg_left (hpoly ((x-a)/CurieWeiss.Physical.w p))
      (div_nonneg hC.le hn.le)
    have heq : -(c/2)*((x-a)/CurieWeiss.Physical.w p)^2 =
      -(c/2)*(x-a)^2/CurieWeiss.Physical.w p^2 := by rw [div_pow]; ring
    rw [heq] at hpol
    calc
      |v| ≤ C/(p.N:ℝ)*(1+((x-a)/CurieWeiss.Physical.w p)^4)*
        Real.exp (-c*((x-a)/CurieWeiss.Physical.w p)^2) := hv
      _ = C/(p.N:ℝ)*((1+((x-a)/CurieWeiss.Physical.w p)^4)*
        Real.exp (-c*((x-a)/CurieWeiss.Physical.w p)^2)) := by ring
      _ ≤ C/(p.N:ℝ)*(B*Real.exp (-(c/2)*(x-a)^2/CurieWeiss.Physical.w p^2)) := hpol
      _ = G a x := by dsimp only [G]; ring
  have hQcompact : IsCompact (completeWellRegion p) :=
    (completeWellIndices p).isCompact_biUnion (fun k _=>isCompact_Icc)
  have hQphysical := completeWellRegion_physical p hK
  have hQclosed : completeWellRegion p⊆Icc (-1:ℝ) 1 :=
    fun x hx => Ioo_subset_Icc_self (hQphysical hx)
  have hDW : ContinuousOn dW (Icc (-1:ℝ) 1) := by
    have ha : ContinuousOn (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p))
        (Icc (-1:ℝ) 1) := (CurieWeiss.continuous_exactAmplitude p.N (CurieWeiss.Physical.beta p)).continuousOn
    have hai := ha.inv₀ (fun x hx => (CurieWeiss.exactAmplitude_pos p.N
      (CurieWeiss.Physical.beta p) x p.N_pos hx.1 hx.2).ne')
    exact (continuousOn_const.mul hai).mul
      ((continuousOn_const.mul (CurieWeiss.Physical.exactPotential_continuousOn p)).neg.rexp)
  have hDS : ContinuousOn dS (Icc (-1:ℝ) 1) :=
    (continuousOn_const.mul (CurieWeiss.Physical.exactPotential_continuousOn p)).rexp
  have hGW : ContinuousOn gW (completeWellRegion p) :=
    (actual_uncut_well_contDiffOn p).continuousOn.mono hQphysical
  have hGS : Continuous gS :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (CurieWeiss.continuous_entropyPotential (CurieWeiss.Physical.beta p))).rexp)
  have hWcont : ContinuousOn (fun x=>|dW x-gW x|) (completeWellRegion p) :=
    ((hDW.mono hQclosed).sub hGW).abs
  have hWint : IntegrableOn (fun x=>|dW x-gW x|) (completeWellRegion p) :=
    hWcont.integrableOn_compact (μ:=volume) hQcompact
  have hWbound (x:ℝ) (hx:x∈completeWellRegion p) : |dW x-gW x|≤G (-CurieWeiss.Physical.s p) x := by
    have hwindow := completeWellRegion_outer p hK x hx
    let X : CurieWeiss.Hybrid.WellCoordinate p :=
      ⟨⟨x,CurieWeiss.Hybrid.well_window_is_physical p x hwindow⟩,hwindow⟩
    have hactual := ((hpair p i hp).1 X).1
    apply hpoint (-CurieWeiss.Physical.s p) x (dW x-gW x)
    simpa only [CurieWeiss.Hybrid.wellDiffusion,CurieWeiss.Hybrid.wellReference,
      CurieWeiss.Physical.a,CurieWeiss.Physical.V,CurieWeiss.Physical.F,
      X,dW,gW,sub_neg_eq_add] using hactual
  have hWL1 : (∫ x in completeWellRegion p,|dW x-gW x|)≤
      (C*B*M)*CurieWeiss.Physical.w p/(p.N:ℝ) := by
    calc
      _ ≤ ∫ x in completeWellRegion p,G (-CurieWeiss.Physical.s p) x :=
        setIntegral_mono_on hWint (hGint _).integrableOn hQcompact.measurableSet hWbound
      _ ≤ ∫ x:ℝ,G (-CurieWeiss.Physical.s p) x :=
        setIntegral_le_integral (hGint _) (Filter.Eventually.of_forall (hGnon _))
      _ ≤ _ := hGtotal _
  have hpos : CurieWeiss.Physical.position p i.val≤0 :=
    (CurieWeiss.Physical.initial_position_neg p i hK).le
  have hJ : Icc (CurieWeiss.Physical.position p i.val) 0⊆Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨(CurieWeiss.Physical.position_bounds p i.val).1.trans hx.1,hx.2.trans (by norm_num)⟩
  have hSint : IntervalIntegrable (fun x=>|dS x-gS x|) volume
      (CurieWeiss.Physical.position p i.val) 0 :=
    (((hDS.mono hJ).sub hGS.continuousOn).abs).intervalIntegrable_of_Icc hpos
  have hSbound (x:ℝ) (hx:x∈Icc (CurieWeiss.Physical.position p i.val) 0) : |dS x-gS x|≤G 0 x := by
    let X : CurieWeiss.Physical.Coordinate := ⟨x,hJ hx⟩
    have hactual := ((hpair p i hp).2 X hx).1
    apply hpoint 0 x (dS x-gS x)
    simpa only [CurieWeiss.Hybrid.saddleDiffusion,CurieWeiss.Hybrid.saddleReference,
      CurieWeiss.Physical.V,CurieWeiss.Physical.H,CurieWeiss.Physical.F,sub_zero] using hactual
  have hSL1 : (∫ x in CurieWeiss.Physical.position p i.val..0,|dS x-gS x|)≤
      (C*B*M)*CurieWeiss.Physical.w p/(p.N:ℝ) := by
    calc
      _ ≤ ∫ x in CurieWeiss.Physical.position p i.val..0,G 0 x :=
        intervalIntegral.integral_mono_on hpos hSint (hGint 0).intervalIntegrable hSbound
      _ ≤ ∫ x:ℝ,G 0 x := by
        rw [intervalIntegral.integral_of_le hpos]
        exact setIntegral_le_integral (hGint 0) (Filter.Eventually.of_forall (hGnon 0))
      _ ≤ _ := hGtotal 0
  exact ⟨hWint,hWL1,hSint,hSL1⟩

-- Dependency audit:
-- SEALED actual_profile_pair error clauses only; GaussianMoments pointwise
-- envelope m0/m4 and integrated m0 at c/2. All C,c,M,B,D precede p,i.
-- Continuity: genuine exactAmplitude/exactPotential on Icc, entropy expression,
-- and actual_uncut_well_contDiffOn from direct sqrt/log proof.
-- No old DIRECT paired/central theorem, cutoff estimate, or modified profile.

                                                                     
-- Consumes actual complete-cell and actual edge-cell midpoint bounds and
-- actual_uncut_profile_L1. No cutoff profile or generic substituted domain.

private theorem actual_mesh_width_ratio (p:CurieWeiss.Physical.Parameters) :
    CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p^2 = 4*p.delta/(p.N:ℝ) := by
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hnd : 0<(p.N:ℝ)*p.delta := mul_pos hn p.delta_pos
  have hw2 : CurieWeiss.Physical.w p^2=1/((p.N:ℝ)*p.delta) := by
    unfold CurieWeiss.Physical.w
    rw [one_div_pow,Real.sq_sqrt hnd.le]
  rw [hw2]
  unfold CurieWeiss.Physical.h
  field_simp [hn.ne',p.delta_pos.ne'] <;> ring

private theorem actual_mesh_quadrature_scale (p:CurieWeiss.Physical.Parameters)
    (C:ℝ) (hC:0≤C) :
    C*CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p ≤
      C*CurieWeiss.Physical.w p/(p.N:ℝ) := by
  have hw := CurieWeiss.Physical.w_pos p
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have heq : CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p =
      (CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p^2)*CurieWeiss.Physical.w p := by
    field_simp [hw.ne'] <;> ring
  have hratio := actual_mesh_width_ratio p
  have hδ : 4*p.delta≤1 := by linarith only [p.delta_le]
  have hmul := mul_le_mul_of_nonneg_left hδ
    (show 0≤C*CurieWeiss.Physical.w p/(p.N:ℝ) by positivity)
  calc
    _ = C*(CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p) := by ring
    _ = C*((4*p.delta/(p.N:ℝ))*CurieWeiss.Physical.w p) := by rw [heq,hratio]
    _ ≤ _ := by convert hmul using 1 <;> ring

private theorem actual_both_quadrature_costs :
    ∃ C K0:ℝ, 0<C ∧ 1≤K0 ∧
    ∀ (p:CurieWeiss.Physical.Parameters) (i:CurieWeiss.Physical.Initial p),
      K0≤CurieWeiss.Physical.K p →
      ∃ lo hi:CurieWeiss.Physical.State p,
        lo≤hi ∧ completeWellRegion p=
          Icc (CurieWeiss.Physical.position p lo-CurieWeiss.Physical.h p/2)
            (CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2) ∧
        let gW:ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
          Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
            CurieWeiss.Physical.wellF p)))
        let gS:ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
          Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
        let EW:ℝ := |(∫ x in completeWellRegion p,gW x)-
          CurieWeiss.Physical.h p*∑ k∈Finset.Ico lo.val (hi.val+1),gW (CurieWeiss.magnetization p.N k)|
        let ES:ℝ := |(∫ x in CurieWeiss.Physical.position p i.val..0,gS x)-
          CurieWeiss.Physical.h p*∑ k∈Finset.Ico i.val.val (p.N/2),gS (CurieWeiss.edgeMidpoint p.N k)|
        EW≤C*CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p ∧
        ES≤C*CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p ∧
        EW≤C*CurieWeiss.Physical.w p/(p.N:ℝ) ∧
        ES≤C*CurieWeiss.Physical.w p/(p.N:ℝ) := by
  obtain ⟨D,K0,hD,hK0,hL1⟩ := actual_uncut_profile_L1
  refine ⟨D/8,K0,by positivity,hK0,?_⟩
  intro p i hp
  have hK : 1≤CurieWeiss.Physical.K p := hK0.trans hp
  obtain ⟨lo,hi,hle,hQ,hWquad⟩ := actual_complete_well_midpoint_error p hK
  refine ⟨lo,hi,hle,hQ,?_⟩
  let gW:ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
      CurieWeiss.Physical.wellF p)))
  let gS:ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
  let a := CurieWeiss.Physical.position p lo-CurieWeiss.Physical.h p/2
  let b := CurieWeiss.Physical.position p hi+CurieWeiss.Physical.h p/2
  have hh : 0≤CurieWeiss.Physical.h p := by
    unfold CurieWeiss.Physical.h
    positivity
  have hmono : CurieWeiss.Physical.position p lo≤CurieWeiss.Physical.position p hi :=
    CurieWeiss.magnetization_monotone p.N p.N_pos hle
  have hab : a≤b := by dsimp only [a,b]; linarith only [hmono,hh]
  -- Exact domain identification. The only discrepancy Icc/Ioc is a null endpoint.
  have hset (f:ℝ→ℝ) : (∫ x in completeWellRegion p,f x)=(∫ x in a..b,f x) := by
    rw [hQ]
    change (∫ x in Icc a b,f x)=(∫ x in a..b,f x)
    rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  change |(∫ x in a..b,gW x)-CurieWeiss.Physical.h p*
      ∑ k∈Finset.Ico lo.val (hi.val+1),gW (CurieWeiss.magnetization p.N k)|≤
    (CurieWeiss.Physical.h p^2/8)*(∫ x in a..b,|deriv (deriv gW) x|) at hWquad
  rw [←hset gW,←hset (fun x=>|deriv (deriv gW) x|)] at hWquad
  have hSQuad := actual_saddle_midpoint_error p i hK
  have hWcost := hWquad.trans (mul_le_mul_of_nonneg_left (hL1 p i hp).2.1
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ)≤8)))
  have hScost := hSQuad.trans (mul_le_mul_of_nonneg_left (hL1 p i hp).2.2.2
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ)≤8)))
  have hcosteq : (CurieWeiss.Physical.h p^2/8)*(D/CurieWeiss.Physical.w p)=
      (D/8)*CurieWeiss.Physical.h p^2/CurieWeiss.Physical.w p := by ring
  rw [hcosteq] at hWcost hScost
  have hscale := actual_mesh_quadrature_scale p (D/8) (by positivity)
  exact ⟨hWcost,hScost,hWcost.trans hscale,hScost.trans hscale⟩

-- API checked: MeasureTheory.integral_Icc_eq_integral_Ioc, Bochner/Set.lean699,
-- no integrability premise; intervalIntegral.integral_of_le identifies Ioc.
-- Both profiles, original state/edge centers, all complete cells and exact Q
-- remain unchanged. C=D/8 and K0 precede p and all nearest-start minimizers.

/- UNCOMPILED PROOF PREPARATION ONLY. No production edits/builds.
   Insert in Provider.JointGreenComparison; uses existing genuine low-level
   localization APIs, actual completeWellRegion_inner and actual entropy F.
   Source392–393, one-sided width windows. See the precisely bounded remaining
   well set-integral lifting obligation at the end; it is NOT asserted proved. -/

open CurieWeiss.Physical

private theorem reference_width_eighth (p : Parameters) (hK : 64≤K p) :
    0<w p ∧ w p≤Real.sqrt p.delta/8 ∧
      (p.N:ℝ)*p.delta*w p^2=1 := by
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hr := Real.sqrt_nonneg p.delta
  have hKs : (8:ℝ)≤Real.sqrt (K p) :=
    (Real.le_sqrt' (by norm_num)).2 (by norm_num; exact hK)
  have hw : w p≤Real.sqrt p.delta/8 := by
    rw [w_eq_sqrt_delta_div_sqrt_K]
    exact div_le_div_of_nonneg_left hr (by norm_num) hKs
  have hw2 : w p^2=1/((p.N:ℝ)*p.delta) := by
    dsimp only [w]
    rw [one_div_pow,Real.sq_sqrt (mul_pos hn p.delta_pos).le]
  refine ⟨w_pos p,hw,?_⟩
  rw [hw2]
  field_simp [hn.ne',p.delta_pos.ne']

/-- Actual entropy reference, not a substituted generic Gaussian. -/
private theorem actual_well_reference_width_lower (p : Parameters) (hK : 64≤K p)
    (x : ℝ) (hx : |x+s p|≤w p) :
    Real.exp (-6:ℝ)≤(Real.sqrt (1-x^2))⁻¹*
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p))) := by
  have hdelta := p.delta_pos
  let F := CurieWeiss.entropyPotential (beta p)
  let center := -s p
  let S := Icc (min center x) (max center x)
  have hk1 : 1≤K p := (by norm_num : (1:ℝ)≤64).trans hK
  obtain ⟨hw,hwsmall,hscale⟩ := reference_width_eighth p hK
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrsmall : Real.sqrt p.delta≤1/10 := by nlinarith only [hr,hr2,p.delta_le]
  have hs := s_mem_Ioo p
  have hs2 := (s_bounds p).2
  have hsb : s p≤(7/4:ℝ)*Real.sqrt p.delta := by
    nlinarith only [hs.1,hs2,hr,hr2]
  have hc : |center|≤2*Real.sqrt p.delta := by
    dsimp only [center]
    rw [abs_neg,abs_of_pos hs.1]
    linarith only [hsb,hr]
  have hx2 : |x|≤2*Real.sqrt p.delta := by
    apply abs_le.mpr
    have ha := abs_le.mp hx
    constructor <;> linarith only [ha.1,ha.2,hwsmall,hsb,hs.1,hr]
  have hzero : CurieWeiss.thermodynamicSlope (1+p.delta) center=0 :=
    centered_thermodynamicSlope_zero p center (Or.inl rfl)
  have hseg (y : ℝ) (hy : y∈S) := centered_segment_bounds center x y
    (2*Real.sqrt p.delta) hc hx2 hy
  have hd (y : ℝ) (hy : y∈S) :
      HasDerivWithinAt F (CurieWeiss.thermodynamicSlope (beta p) y) S y :=
    (CurieWeiss.hasDerivAt_entropyPotential (beta p) y
      (centered_thermodynamicSlope_derivative_bounds p y (hseg y hy).1).1).hasDerivWithinAt
  have hnorm (y : ℝ) (hy : y∈S) :
      ‖CurieWeiss.thermodynamicSlope (beta p) y‖≤6*p.delta*w p := by
    have h := centered_thermodynamicSlope_lipschitz p center y hc (hseg y hy).1
    rw [hzero,sub_zero] at h
    have hdist : |y-center|≤w p := (hseg y hy).2.trans
      (by simpa only [center,sub_neg_eq_add] using hx)
    have hh := h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    simpa only [Real.norm_eq_abs,beta] using hh
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm
    (convex_Icc _ _) (show center∈S from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show x∈S from ⟨min_le_right _ _,le_max_right _ _⟩)
  have hphase : |F x-F center|≤6*p.delta*w p^2 := by
    have hh := hMVT.trans (mul_le_mul_of_nonneg_left
      (show |x-center|≤w p by simpa only [center,sub_neg_eq_add] using hx)
      (by positivity : 0≤6*p.delta*w p))
    simpa only [Real.norm_eq_abs,mul_assoc,pow_two] using hh
  have hphase' : |CurieWeiss.entropyPotential (beta p) x-wellF p|≤6*p.delta*w p^2 := by
    have hp : |CurieWeiss.entropyPotential (beta p) x-
        CurieWeiss.entropyPotential (beta p) (-s p)|≤6*p.delta*w p^2 := hphase
    rw [CurieWeiss.entropyPotential_even] at hp
    exact hp
  have hNphase : (p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)≤6 := by
    calc
      _ ≤ (p.N:ℝ)*(6*p.delta*w p^2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hphase') hn.le
      _ = 6*((p.N:ℝ)*p.delta*w p^2) := by ring
      _ = 6 := by rw [hscale]; ring
  have hExp : Real.exp (-6:ℝ)≤
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p))) :=
    Real.exp_le_exp.mpr (by linarith only [hNphase])
  have hxhalf : |x|≤1/2 := hx2.trans (by linarith only [hrsmall])
  have hxsq : x^2≤1/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hxhalf 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  have hrad : 0<1-x^2 := by linarith only [hxsq]
  have hR : 0<Real.sqrt (1-x^2) := Real.sqrt_pos.mpr hrad
  have hR1 : Real.sqrt (1-x^2)≤1 := by
    have hh := Real.sq_sqrt hrad.le
    nlinarith only [hh,hR,sq_nonneg x]
  have hA : (1:ℝ)≤(Real.sqrt (1-x^2))⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hR).2 (by simpa only [one_mul] using hR1)
  exact hExp.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA
      (Real.exp_pos (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))).le)

private theorem reference_one_width_precedes_initial (p : Parameters)
    (hK : 64≤K p) (i : Initial p) : position p i.val≤-w p := by
  have hk1 : 1≤K p := (by norm_num : (1:ℝ)≤64).trans hK
  have hneg := initial_position_neg p i hk1
  have hlo := (initial_position_sqrt_bounds p hk1 i).2
  have hwsmall := (reference_width_eighth p hK).2.1
  have hr := Real.sqrt_nonneg p.delta
  rw [abs_of_neg hneg] at hlo
  linarith only [hlo,hwsmall,hr]

/-- Complete actual reference saddle-integral lower bound, valid for every tie. -/
private theorem actual_reference_saddle_integral_lower :
    ∃ c K0 : ℝ, 0<c ∧ 64≤K0 ∧ ∀ (p : Parameters) (i : Initial p), K0≤K p →
      c*w p≤∫ x in position p i.val..0,
        Real.cosh (beta p*x)*Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x) := by
  obtain ⟨c,hc,K1,hK1,hlocal⟩ := local_saddle_profiles_lower
  refine ⟨c,max 64 K1,hc,le_max_left _ _,?_⟩
  intro p i hp
  have h64 : 64≤K p := (le_max_left 64 K1).trans hp
  have h1 : K1≤K p := (le_max_right 64 K1).trans hp
  have hk1 : 1≤K p := (by norm_num : (1:ℝ)≤64).trans h64
  let f : ℝ→ℝ := fun x => Real.cosh (beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)
  have hcont : Continuous f := (Real.continuous_cosh.comp
    (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (CurieWeiss.continuous_entropyPotential (beta p))).rexp)
  have hfi : IntervalIntegrable f volume (position p i.val) 0 :=
    hcont.intervalIntegrable _ _
  have hstart := reference_one_width_precedes_initial p h64 i
  have hw := w_pos p
  have hab : -w p≤(0:ℝ) := by linarith only [hw]
  have hlocalf (x : ℝ) (hx : x∈Icc (-w p) (0:ℝ)) : c≤f x := by
    have he := (hlocal p h1 x hx.1 hx.2).1
    have hh := mul_le_mul_of_nonneg_right (Real.one_le_cosh (beta p*x))
      (Real.exp_pos ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)).le
    exact he.trans (by simpa only [one_mul,beta,f] using hh)
  have hstrip : c*w p≤∫ x in (-w p)..(0:ℝ),f x := by
    calc
      _ = ∫ _x in (-w p)..(0:ℝ),c := by
        simp only [intervalIntegral.integral_const,smul_eq_mul,zero_sub,neg_neg]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hcont.intervalIntegrable _ _) hlocalf
  have hnon : 0≤ᵐ[volume.restrict (Ioc (position p i.val) 0)] f :=
    Filter.Eventually.of_forall (fun x => mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le)
  exact hstrip.trans (intervalIntegral.integral_mono_interval hstart hab le_rfl hnon hfi)


private theorem well_window_integral_lift (g:ℝ→ℝ) (Q:Set ℝ) (s w c:ℝ)
    (hw:0≤w) (hIntQ:IntegrableOn g Q) (hnonneg:∀x,0≤g x)
    (hJQ:Icc (-s) (-s+w)⊆Q) (hLower:∀x∈Icc (-s) (-s+w),c≤g x) :
    c*w≤∫ x in Q,g x := by
  have hIntJ : IntegrableOn g (Icc (-s) (-s+w)) := hIntQ.mono_set hJQ
  have hConst : IntegrableOn (fun _:ℝ=>c) (Icc (-s) (-s+w)) :=
    continuousOn_const.integrableOn_compact (μ:=volume) isCompact_Icc
  have hLocal : (∫ x in Icc (-s) (-s+w),c) ≤ ∫ x in Icc (-s) (-s+w),g x :=
    MeasureTheory.setIntegral_mono_on hConst hIntJ measurableSet_Icc hLower
  have hLength : (∫ x in Icc (-s) (-s+w),c)=c*w := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (by linarith only [hw] : -s≤-s+w),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hLift : (∫ x in Icc (-s) (-s+w),g x)≤∫ x in Q,g x :=
    MeasureTheory.setIntegral_mono_set hIntQ
      (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall (fun x hx =>hJQ hx))
  rw [hLength] at hLocal
  exact hLocal.trans hLift



private theorem actual_reference_well_integral_lower (p : CurieWeiss.Physical.Parameters)
    (hK : 64 ≤ CurieWeiss.Physical.K p) :
    Real.exp (-6:ℝ)*CurieWeiss.Physical.w p ≤
      ∫ x in completeWellRegion p, (Real.sqrt (1-x^2))⁻¹ *
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
          CurieWeiss.Physical.wellF p))) := by
  let g : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹ *
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
      CurieWeiss.Physical.wellF p)))
  have h1 : 1 ≤ CurieWeiss.Physical.K p := (by norm_num : (1:ℝ)≤64).trans hK
  have hw := CurieWeiss.Physical.w_pos p
  have hQ : IsCompact (completeWellRegion p) :=
    (completeWellIndices p).isCompact_biUnion (fun k _ => isCompact_Icc)
  have hcont : ContinuousOn g (completeWellRegion p) :=
    (actual_uncut_well_contDiffOn p).continuousOn.mono (completeWellRegion_physical p h1)
  have hint : IntegrableOn g (completeWellRegion p) := hcont.integrableOn_compact (μ:=volume) hQ
  have hnon (x:ℝ) : 0 ≤ g x := by dsimp only [g]; positivity
  have hdist (x:ℝ) (hx : x∈Icc (-CurieWeiss.Physical.s p)
      (-CurieWeiss.Physical.s p+CurieWeiss.Physical.w p)) :
      |x+CurieWeiss.Physical.s p| ≤ CurieWeiss.Physical.w p := by
    apply abs_le.mpr
    constructor <;> linarith only [hx.1,hx.2,hw]
  have hJQ : Icc (-CurieWeiss.Physical.s p) (-CurieWeiss.Physical.s p+CurieWeiss.Physical.w p)
      ⊆ completeWellRegion p := by
    intro x hx
    exact completeWellRegion_inner p h1 x ((hdist x hx).trans (reference_width_eighth p hK).2.1)
  exact well_window_integral_lift g (completeWellRegion p) (CurieWeiss.Physical.s p)
    (CurieWeiss.Physical.w p) (Real.exp (-6)) hw.le hint hnon hJQ
    (fun x hx => actual_well_reference_width_lower p hK x (hdist x hx))

private theorem actual_reference_pair_integral_lower :
    ∃ c K0 : ℝ, 0 < c ∧ 64 ≤ K0 ∧
    ∀ (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      c*CurieWeiss.Physical.w p ≤
        (∫ x in completeWellRegion p, (Real.sqrt (1-x^2))⁻¹ *
          Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-
            CurieWeiss.Physical.wellF p)))) ∧
      c*CurieWeiss.Physical.w p ≤
        (∫ x in CurieWeiss.Physical.position p i.val..0,
          Real.cosh (CurieWeiss.Physical.beta p*x)*
            Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)) := by
  obtain ⟨c,K0,hc,hK0,hsaddle⟩ := actual_reference_saddle_integral_lower
  refine ⟨min (Real.exp (-6)) c,K0,lt_min (Real.exp_pos _) hc,hK0,?_⟩
  intro p i hp
  have hw := (CurieWeiss.Physical.w_pos p).le
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left (Real.exp (-6)) c) hw).trans
    (actual_reference_well_integral_lower p (hK0.trans hp)),
    (mul_le_mul_of_nonneg_right (min_le_right (Real.exp (-6)) c) hw).trans (hsaddle p i hp)⟩


private theorem actual_diffusion_resistance_comparison :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
    ∀ (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      |CurieWeiss.Physical.RD p i/(p.N:ℝ) -
        (∫ x in CurieWeiss.Physical.position p i.val..0,
          Real.cosh (CurieWeiss.Physical.beta p*x)*
            Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x))| ≤
        C*CurieWeiss.Physical.w p/(p.N:ℝ) := by
  obtain ⟨C,K0,hC,hK0,hprofiles⟩ := actual_profile_difference_L1
  refine ⟨C,K0,hC,hK0,?_⟩
  intro p i hp
  have hK : 1 ≤ CurieWeiss.Physical.K p := hK0.trans hp
  have hn : (p.N:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr p.N_pos)
  let f : ℝ→ℝ := fun x => Real.exp ((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x)
  let g : ℝ→ℝ := fun x => Real.cosh (CurieWeiss.Physical.beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x)
  have hstart : CurieWeiss.Physical.position p i.val ≤ 0 :=
    (CurieWeiss.Physical.initial_position_neg p i hK).le
  have hJ : Icc (CurieWeiss.Physical.position p i.val) 0 ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨(CurieWeiss.Physical.position_bounds p i.val).1.trans hx.1,hx.2.trans (by norm_num)⟩
  have hf : IntervalIntegrable f volume (CurieWeiss.Physical.position p i.val) 0 :=
    ((continuousOn_const.mul (CurieWeiss.Physical.exactPotential_continuousOn p)).rexp.mono hJ).intervalIntegrable_of_Icc hstart
  have hg : IntervalIntegrable g volume (CurieWeiss.Physical.position p i.val) 0 :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (CurieWeiss.continuous_entropyPotential (CurieWeiss.Physical.beta p))).rexp)).intervalIntegrable _ _
  have hgauge : CurieWeiss.Physical.RD p i/(p.N:ℝ) =
      ∫ x in CurieWeiss.Physical.position p i.val..0,f x := by
    unfold CurieWeiss.Physical.RD
    rw [mul_div_cancel_left₀ _ hn]
    apply intervalIntegral.integral_congr
    intro x hx
    exact (CurieWeiss.scale_density_gauge p.N (CurieWeiss.Physical.beta p)
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p)) x p.N_pos).symm
  change |CurieWeiss.Physical.RD p i/(p.N:ℝ)-
    (∫ x in CurieWeiss.Physical.position p i.val..0,g x)| ≤ C*CurieWeiss.Physical.w p/(p.N:ℝ)
  rw [hgauge,←intervalIntegral.integral_sub hf hg]
  exact (intervalIntegral.abs_integral_le_integral_abs hstart).trans (hprofiles p i hp).2.2.2

                                                                  
-- No production edit. Source CW_comparison_proof.tex394–402 (cw-common).
-- Genuine reused tail only: Physical.diffusion_centered_well_tail,
-- Canonical/Pilot/IntegratedProfileComparison.lean905–919.

private theorem actual_diffusion_well_mass_comparison :
    ∃ C c K0:ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
    ∀ p:CurieWeiss.Physical.Parameters, K0≤CurieWeiss.Physical.K p →
      |Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellU p)*CurieWeiss.Physical.WD p-
        (∫ x in completeWellRegion p,
          (Real.sqrt (1-x^2))⁻¹ * Real.exp (-((p.N:ℝ)*
            (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-CurieWeiss.Physical.wellF p))))| ≤
        C*CurieWeiss.Physical.w p*(1/(p.N:ℝ)+Real.exp (-c*CurieWeiss.Physical.K p)) := by
  obtain ⟨Cp,Kp,hCp,hKp,hprofiles⟩ := actual_profile_difference_L1
  obtain ⟨ct,Ct,Kt,hct,hCt,hKt,htail⟩ := CurieWeiss.Physical.diffusion_centered_well_tail
  refine ⟨Cp+Ct,ct,max Kp Kt,add_pos hCp hCt,hct,hKp.trans (le_max_left _ _),?_⟩
  intro p hp
  have hpp : Kp≤CurieWeiss.Physical.K p := (le_max_left _ _).trans hp
  have hpt : Kt≤CurieWeiss.Physical.K p := (le_max_right _ _).trans hp
  have hK : 1≤CurieWeiss.Physical.K p := hKp.trans hpp
  obtain ⟨i⟩ := CurieWeiss.Physical.initial_nonempty p
  let S:Set ℝ := Icc (-1:ℝ) 0
  let Q := completeWellRegion p
  let UP:ℝ→ℝ := CurieWeiss.adjustedPotential p.N (CurieWeiss.Physical.beta p)
    (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p))
  let T:Set ℝ := S∩{x:ℝ|Real.sqrt p.delta/8≤|x+CurieWeiss.Physical.s p|}
  let e:ℝ := Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellU p)
  let f:ℝ→ℝ := fun x=>e*(CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x)⁻¹ *
    Real.exp (-((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x))
  let g:ℝ→ℝ := fun x=>(Real.sqrt (1-x^2))⁻¹ * Real.exp (-((p.N:ℝ)*
    (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) x-CurieWeiss.Physical.wellF p)))
  let v:ℝ→ℝ := fun x=>(CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x*
    Real.cosh (CurieWeiss.Physical.beta p*x))⁻¹ * Real.exp (-((p.N:ℝ)*UP x))
  have hQcompact:IsCompact Q := (completeWellIndices p).isCompact_biUnion (fun k _=>isCompact_Icc)
  have hQmeas:MeasurableSet Q := hQcompact.measurableSet
  have hQS:Q⊆S := by
    intro x hx
    have hm := well_window_mem p hK x (completeWellRegion_outer p hK x hx)
    exact ⟨hm.1.le,hm.2.le⟩
  have hSphys:S⊆Icc (-1:ℝ) 1 := fun x hx=>⟨hx.1,hx.2.trans (by norm_num)⟩
  have hfcont : ContinuousOn f (Icc (-1:ℝ) 1) := by
    have ha : ContinuousOn (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p))
        (Icc (-1:ℝ) 1) := (CurieWeiss.continuous_exactAmplitude p.N (CurieWeiss.Physical.beta p)).continuousOn
    have hai := ha.inv₀ (fun x hx => (CurieWeiss.exactAmplitude_pos p.N
      (CurieWeiss.Physical.beta p) x p.N_pos hx.1 hx.2).ne')
    exact (continuousOn_const.mul hai).mul
      ((continuousOn_const.mul (CurieWeiss.Physical.exactPotential_continuousOn p)).neg.rexp)
  have hfS:IntegrableOn f S := ((hfcont.mono hSphys).integrableOn_compact (μ:=volume) isCompact_Icc)
  have hfQ:IntegrableOn f Q := hfS.mono_set hQS
  have hQphys:Q⊆Ioo (-1:ℝ) 1 := completeWellRegion_physical p hK
  have hgQ:IntegrableOn g Q :=
    (((actual_uncut_well_contDiffOn p).continuousOn.mono hQphys).integrableOn_compact
      (μ:=volume) hQcompact)
  have hfnon (x:ℝ) (hx:x∈S):0≤f x := by
    have hphys := hSphys hx
    have ha := CurieWeiss.exactAmplitude_pos p.N (CurieWeiss.Physical.beta p) x
      p.N_pos hphys.1 hphys.2
    dsimp only [f,e]
    positivity
  have hfg:f=(fun x=>e*v x) := by
    funext x
    dsimp only [f,v,UP]
    rw [mul_assoc,CurieWeiss.speed_density_gauge p.N (CurieWeiss.Physical.beta p)
      (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p))
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p)) x p.N_pos]
  have hmass:e*CurieWeiss.Physical.WD p=∫ x in S,f x := by
    calc
      _ = e*(∫ x in S,v x) := by
        change e*(∫ x in (-1:ℝ)..0,v x)=e*(∫ x in Icc (-1:ℝ) 0,v x)
        rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤0),integral_Icc_eq_integral_Ioc]
      _ = _ := by rw [hfg,integral_const_mul]
  have hTData:MeasurableSet T ∧ IntegrableOn v T ∧
      e*(∫ x in T,v x)≤Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p) :=
    htail p hpt
  have hfT:IntegrableOn f T := hfS.mono_set (fun x hx=>hx.1)
  have hTf:(∫ x in T,f x)≤Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p) := by
    rw [hfg,integral_const_mul]
    exact hTData.2.2
  have houtside:S\Q⊆T := by
    intro x hx
    refine ⟨hx.1,?_⟩
    change Real.sqrt p.delta/8 ≤ |x+CurieWeiss.Physical.s p|
    apply le_of_not_gt
    intro hdist
    exact hx.2 (completeWellRegion_inner p hK x hdist.le)
  have hnonT:0≤ᵐ[volume.restrict T] f := by
    filter_upwards [ae_restrict_mem hTData.1] with x hx
    exact hfnon x hx.1
  have hTailMono:(∫ x in S\Q,f x)≤∫ x in T,f x :=
    setIntegral_mono_set hfT hnonT
      (Filter.Eventually.of_forall (fun x hx=>houtside hx))
  have hDiffMeas:MeasurableSet (S\Q) := measurableSet_Icc.diff hQmeas
  have hTailNon:0≤∫ x in S\Q,f x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hDiffMeas] with x hx
    exact hfnon x hx.1
  have hTail:(∫ x in S\Q,f x)≤Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p) :=
    hTailMono.trans hTf
  have hSplit:(∫ x in S,f x)=(∫ x in Q,f x)+(∫ x in S\Q,f x) := by
    have hs := setIntegral_sdiff hQmeas hfS hQS
    linarith only [hs]
  have hCentral:|(∫ x in Q,f x)-(∫ x in Q,g x)|≤Cp*CurieWeiss.Physical.w p/(p.N:ℝ) := by
    rw [←integral_sub hfQ hgQ]
    exact (MeasureTheory.abs_integral_le_integral_abs
      (μ:=volume.restrict Q) (f:=fun x=>f x-g x)).trans (hprofiles p i hpp).2.1
  change |e*CurieWeiss.Physical.WD p-(∫ x in Q,g x)|≤_
  rw [hmass,hSplit]
  have hAlg:(∫ x in Q,f x)+(∫ x in S\Q,f x)-(∫ x in Q,g x)=
      ((∫ x in Q,f x)-(∫ x in Q,g x))+(∫ x in S\Q,f x) := by ring
  rw [hAlg]
  have hsum:|((∫ x in Q,f x)-(∫ x in Q,g x))+(∫ x in S\Q,f x)|≤
      Cp*CurieWeiss.Physical.w p/(p.N:ℝ)+Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p) := by
    exact (abs_add_le _ _).trans (add_le_add hCentral (by simpa only [abs_of_nonneg hTailNon] using hTail))
  have hw:0≤CurieWeiss.Physical.w p := (CurieWeiss.Physical.w_pos p).le
  have hn:0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hcross1:0≤Cp*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p) := by positivity
  have hcross2:0≤Ct*CurieWeiss.Physical.w p/(p.N:ℝ) := by positivity
  calc
    _ ≤ Cp*CurieWeiss.Physical.w p/(p.N:ℝ)+Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p) := hsum
    _ ≤ Cp*CurieWeiss.Physical.w p/(p.N:ℝ)+Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p)+
        Cp*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p)+Ct*CurieWeiss.Physical.w p/(p.N:ℝ) := by
      linarith only [hcross1,hcross2]
    _ = _ := by ring

-- Domain/API audit: exact S=Icc[-1,0] and exact Q unchanged; Icc/Ioc endpoint
-- conversion only in hmass. Q complement is embedded into the PUBLIC source
-- tail T using proved r/8 inclusion of Q. No tail hypothesis was invented.
-- setIntegral_sdiff (measurable Q) (integrable f on S) (Q⊆S) identifies the
-- discarded mass exactly. Nonnegativity is proved only on physical sets.

                                                              
                                                                             
                                                                        
                                                           

open CurieWeiss.Physical

private theorem actual_reference_pair_integral_upper :
    ∃ C : ℝ, 0<C ∧ ∀ (p : Parameters) (i : Initial p), 1≤K p →
      let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹*
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))
      let gS : ℝ→ℝ := fun x => Real.cosh (beta p*x)*
        Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)
      (∫ x in completeWellRegion p,gW x)≤C*w p ∧
        (∫ x in position p i.val..0,gS x)≤C*w p := by
  obtain ⟨M,hM,hmom⟩ := gaussian_moments_upto_four (1/12) (by norm_num)
  let L : ℝ := 2+Real.cosh 1*Real.exp 1
  have hL : 0<L := by dsimp only [L]; positivity
  have h2L : (2:ℝ)≤L := by
    dsimp only [L]
    have h := mul_pos (Real.cosh_pos (1:ℝ)) (Real.exp_pos (1:ℝ))
    linarith only [h]
  have hsL : Real.cosh 1*Real.exp 1≤L := by dsimp only [L]; linarith
  refine ⟨L*M,mul_pos hL hM,?_⟩
  intro p i hK gW gS
  have hdeltapos := p.delta_pos
  have hw : 0<w p := w_pos p
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hw2 : w p^2=1/((p.N:ℝ)*p.delta) := by
    dsimp only [w]
    rw [one_div_pow,Real.sq_sqrt (mul_pos hn p.delta_pos).le]
  have hwinv : 1/(w p^2)=(p.N:ℝ)*p.delta := by rw [hw2,one_div_one_div]
  let G : ℝ→ℝ→ℝ := fun a x => L*Real.exp (-(1/12:ℝ)*(x-a)^2/w p^2)
  have hGnon (a x : ℝ) : 0≤G a x := by dsimp only [G]; positivity
  have hGint (a : ℝ) : Integrable (G a) := by
    obtain ⟨hi,_⟩ := hmom a (w p) hw 0 (by norm_num)
    simp only [pow_zero,one_mul] at hi
    exact hi.const_mul L
  have hGtotal (a : ℝ) : (∫ x:ℝ,G a x)≤(L*M)*w p := by
    obtain ⟨_,hi⟩ := hmom a (w p) hw 0 (by norm_num)
    simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hi
    dsimp only [G]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hi hL.le).trans_eq (by ring)
  have hQcompact : IsCompact (completeWellRegion p) :=
    (completeWellIndices p).isCompact_biUnion (fun k _=>isCompact_Icc)
  have hQphys : completeWellRegion p⊆Ioo (-1:ℝ) 1 :=
    completeWellRegion_physical p hK
  have hWcont : ContinuousOn gW (completeWellRegion p) :=
    (actual_uncut_well_contDiffOn p).continuousOn.mono hQphys
  have hWint : IntegrableOn gW (completeWellRegion p) :=
    hWcont.integrableOn_compact (μ:=volume) hQcompact
  have hWbound (x : ℝ) (hx : x∈completeWellRegion p) : gW x≤G (-s p) x := by
    have hwindow := completeWellRegion_outer p hK x hx
    have hphysical := well_window_mem p hK x hwindow
    have hcentral := CurieWeiss.Hybrid.well_window_is_central p x hwindow
    have hxhalf : |x|≤1/2 := hcentral.le
    have hxsq : x^2≤1/4 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) hxhalf 2
      rw [sq_abs] at h
      norm_num at h
      exact h
    have hrad : 0<1-x^2 := by linarith only [hxsq]
    have hR := Real.sqrt_pos.mpr hrad
    have hRh : (1/2:ℝ)≤Real.sqrt (1-x^2) := by
      have hs := Real.sq_sqrt hrad.le
      nlinarith only [hs,hR,hxsq]
    have hA : (Real.sqrt (1-x^2))⁻¹≤2 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ hR).2 (by linarith only [hRh])
    have henvelope := entropy_well_envelope p x hphysical.1.le hphysical.2.le
    have hweaken : Real.exp (-(((p.N:ℝ)*p.delta/6)*(x+s p)^2))≤
        Real.exp (-(1/12:ℝ)*(x-(-s p))^2/w p^2) := by
      apply Real.exp_le_exp.mpr
      rw [sub_neg_eq_add]
      have heq : -(1/12:ℝ)*(x+s p)^2/w p^2=
          -(((p.N:ℝ)*p.delta/12)*(x+s p)^2) := by
        rw [hw2]
        field_simp [hn.ne',p.delta_pos.ne']
      rw [heq]
      have hnon : 0≤(p.N:ℝ)*p.delta*(x+s p)^2 := by positivity
      nlinarith only [hnon]
    have hexpsign : -(((p.N:ℝ)*p.delta/6))*(x+s p)^2 = -(((p.N:ℝ)*p.delta/6)*(x+s p)^2) := by ring
    rw [hexpsign] at henvelope
    have hphase : Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))≤
        Real.exp (-(1/12:ℝ)*(x-(-s p))^2/w p^2) := henvelope.trans hweaken
    change (Real.sqrt (1-x^2))⁻¹*
      Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))≤_
    calc
      _ ≤ 2*Real.exp (-(1/12:ℝ)*(x-(-s p))^2/w p^2) :=
        mul_le_mul hA hphase (Real.exp_pos _).le (by norm_num)
      _ ≤ L*Real.exp (-(1/12:ℝ)*(x-(-s p))^2/w p^2) :=
        mul_le_mul_of_nonneg_right h2L (Real.exp_pos _).le
      _ = G (-s p) x := rfl
  have hScont : Continuous gS := (Real.continuous_cosh.comp
    (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (CurieWeiss.continuous_entropyPotential (beta p))).rexp)
  have hSint : IntervalIntegrable gS volume (position p i.val) 0 :=
    hScont.intervalIntegrable _ _
  have hSbound (x : ℝ) (hx : x∈Icc (position p i.val) (0:ℝ)) : gS x≤G 0 x := by
    have hineg := initial_position_neg p i hK
    have hix := (initial_position_sqrt_bounds p hK i).1
    have hxabs : |x|≤2*Real.sqrt p.delta := by
      apply abs_le.mpr
      exact ⟨(abs_le.mp hix).1.trans hx.1,hx.2.trans (by positivity)⟩
    have hr := Real.sqrt_nonneg p.delta
    have hrsq := Real.sq_sqrt p.delta_pos.le
    have hrsmall : Real.sqrt p.delta≤1/10 := by nlinarith only [hr,hrsq,p.delta_le]
    have hxhalf : |x|≤1/2 := hxabs.trans (by linarith only [hrsmall])
    have hβ0 : 0≤beta p := by dsimp only [beta]; linarith only [p.delta_pos]
    have hβ2 : beta p≤2 := by dsimp only [beta]; linarith only [p.delta_le]
    have harg : |beta p*x|≤1 := by
      rw [abs_mul,abs_of_nonneg hβ0]
      have h := mul_le_mul hβ2 hxhalf (abs_nonneg x) (by norm_num : (0:ℝ)≤2)
      norm_num at h
      exact h
    have hH : Real.cosh (beta p*x)≤Real.cosh 1 := by
      apply Real.cosh_le_cosh.2
      simpa only [abs_one] using harg
    have hF := entropy_rounded_saddle_envelope p hK i x hx.1 hx.2
    change Real.cosh (beta p*x)*Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)≤_
    calc
      _ ≤ Real.cosh 1*(Real.exp 1*Real.exp (-(1/12:ℝ)*x^2/w p^2)) :=
        mul_le_mul hH hF (Real.exp_pos _).le (Real.cosh_pos _).le
      _ = (Real.cosh 1*Real.exp 1)*Real.exp (-(1/12:ℝ)*x^2/w p^2) := by ring
      _ ≤ L*Real.exp (-(1/12:ℝ)*x^2/w p^2) :=
        mul_le_mul_of_nonneg_right hsL (Real.exp_pos _).le
      _ = G 0 x := by simp only [G,sub_zero]
  constructor
  · calc
      _ ≤ ∫ x in completeWellRegion p,G (-s p) x :=
        setIntegral_mono_on hWint (hGint _).integrableOn hQcompact.measurableSet hWbound
      _ ≤ ∫ x:ℝ,G (-s p) x :=
        setIntegral_le_integral (hGint _) (Filter.Eventually.of_forall (hGnon _))
      _ ≤ _ := hGtotal _
  · have hab : position p i.val≤0 := (initial_position_neg p i hK).le
    calc
      _ ≤ ∫ x in position p i.val..0,G 0 x :=
        intervalIntegral.integral_mono_on hab hSint (hGint 0).intervalIntegrable hSbound
      _ ≤ ∫ x:ℝ,G 0 x := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral (hGint _) (Filter.Eventually.of_forall (hGnon _))
      _ ≤ _ := hGtotal _

                                                              
                                                                           
                                                                             
                                                                           
                                                                                

open CurieWeiss.Physical

private theorem source_resistance_edge_endpoints_central
    (p : Parameters) (i : Initial p) (hK : 1≤K p) (k : ℕ)
    (hk : k∈Finset.Ico i.val.val (b p)) :
    k<p.N ∧ |CurieWeiss.magnetization p.N k|≤1/2 ∧
      |CurieWeiss.magnetization p.N (k+1)|≤1/2 := by
  have hklo := (Finset.mem_Ico.mp hk).1
  have hkhi := (Finset.mem_Ico.mp hk).2
  have hbN := two_mul_b p
  have hkN : k<p.N := by omega
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hbr : (2:ℝ)*(b p:ℝ)=(p.N:ℝ) := by exact_mod_cast hbN
  have hbzero : CurieWeiss.magnetization p.N (b p)=0 := by
    unfold CurieWeiss.magnetization
    rw [hbr]
    field_simp [hn.ne']
    norm_num
  have hiabs := (initial_position_sqrt_bounds p hK i).1
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hrs : Real.sqrt p.delta≤1/10 := by nlinarith only [hr,hr2,p.delta_le]
  have hihalf : |position p i.val|≤1/2 := hiabs.trans (by linarith only [hrs])
  have hcentral (j : ℕ) (hij : i.val.val≤j) (hjb : j≤b p) :
      |CurieWeiss.magnetization p.N j|≤1/2 := by
    have hlo := CurieWeiss.magnetization_monotone p.N p.N_pos hij
    have hhi := CurieWeiss.magnetization_monotone p.N p.N_pos hjb
    rw [hbzero] at hhi
    apply abs_le.mpr
    constructor
    · exact (abs_le.mp hihalf).1.trans hlo
    · linarith only [hhi]
  exact ⟨hkN,hcentral k hklo hkhi.le,hcentral (k+1) (by omega) (by omega)⟩

private theorem actual_jump_resistance_marginal :
    ∃ C K0 : ℝ, 0<C ∧ 1≤K0 ∧ ∀ (p : Parameters) (i : Initial p), K0≤K p →
      let gS : ℝ→ℝ := fun x => Real.cosh (beta p*x)*
        Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)
      |RJ p i/(p.N:ℝ)-(∫ x in position p i.val..0,gS x)|≤C*w p/(p.N:ℝ) := by
  obtain ⟨Ce,Ke,hCe,hKe,hedge⟩ := symmetric_midpoint_stirling_matching
  obtain ⟨Cq,Kq,hCq,hKq,hquad⟩ := actual_both_quadrature_costs
  obtain ⟨Cu,hCu,hupper⟩ := actual_reference_pair_integral_upper
  let C := Ce*(Cu+Cq)+Cq
  refine ⟨C,max Ke Kq,by dsimp only [C]; positivity,
    hKe.trans (le_max_left _ _),?_⟩
  intro p i hp gS
  have hKeP : Ke≤K p := (le_max_left Ke Kq).trans hp
  have hKqP : Kq≤K p := (le_max_right Ke Kq).trans hp
  have hK : 1≤K p := hKe.trans hKeP
  let n : ℝ := p.N
  let I := Finset.Ico i.val.val (b p)
  let q : ℕ→ℝ := fun k => Cnormal p/h p*CurieWeiss.edgeResistance p.N k (beta p)
  let U := h p*∑ k∈I,gS (CurieWeiss.edgeMidpoint p.N k)
  let IR := ∫ x in position p i.val..0,gS x
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (p.N:ℝ)
    exact_mod_cast p.N_pos
  have hh : 0<h p := by dsimp only [h]; positivity
  have hw : 0<w p := w_pos p
  obtain ⟨lo,hi,hle,hQ,hq⟩ := hquad p i hKqP
  have hqS : |IR-U|≤Cq*w p/n := by
    simpa only [IR,U,I,b] using hq.2.2.2
  have hIR : IR≤Cu*w p := (hupper p i hK).2
  have hqsmall : Cq*w p/n≤Cq*w p := by
    apply (div_le_iff₀ hn).2
    have h := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hCq.le hw.le)
    simpa only [mul_one] using h
  have hU : U≤(Cu+Cq)*w p := by
    have h := (abs_le.mp hqS).1
    nlinarith only [h,hIR,hqsmall]
  have hpoint (k : ℕ) (hk : k∈I) :
      |q k/n-h p*gS (CurieWeiss.edgeMidpoint p.N k)|≤
        (Ce/n)*(h p*gS (CurieWeiss.edgeMidpoint p.N k)) := by
    obtain ⟨hkN,hu,hv⟩ := source_resistance_edge_endpoints_central p i hK k hk
    let e : Edge p := ⟨k,hkN⟩
    have hg : 0<gS (CurieWeiss.edgeMidpoint p.N k) :=
      mul_pos (Real.cosh_pos _) (Real.exp_pos _)
    have hbase : 0<n*h p*gS (CurieWeiss.edgeMidpoint p.N k) := by positivity
    have he := hedge p e hKeP hu hv
    have he' : |q k/(n*h p*gS (CurieWeiss.edgeMidpoint p.N k))-1|≤Ce/n := by
      simpa only [q,rho,gS,e,n,mul_assoc] using he
    have heq : q k/n-h p*gS (CurieWeiss.edgeMidpoint p.N k)=
        (h p*gS (CurieWeiss.edgeMidpoint p.N k))*
          (q k/(n*h p*gS (CurieWeiss.edgeMidpoint p.N k))-1) := by
      field_simp [hn.ne',hh.ne',hg.ne']
    rw [heq,abs_mul,abs_of_pos (mul_pos hh hg)]
    exact (mul_le_mul_of_nonneg_left he' (mul_pos hh hg).le).trans_eq (by ring)
  have hsum : RJ p i/n-U=
      ∑ k∈I,(q k/n-h p*gS (CurieWeiss.edgeMidpoint p.N k)) := by
    change ((∑ k∈I,q k)/n)-U=_
    dsimp only [U]
    rw [Finset.sum_div,Finset.mul_sum,Finset.sum_sub_distrib]
  have hsumabs : |RJ p i/n-U|≤(Ce/n)*U := by
    rw [hsum]
    calc
      _ ≤ ∑ k∈I,|q k/n-h p*gS (CurieWeiss.edgeMidpoint p.N k)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le I
          (fun k => q k/n-h p*gS (CurieWeiss.edgeMidpoint p.N k))
      _ ≤ ∑ k∈I,(Ce/n)*(h p*gS (CurieWeiss.edgeMidpoint p.N k)) :=
        Finset.sum_le_sum hpoint
      _ = (Ce/n)*U := by
        dsimp only [U]
        simp only [Finset.mul_sum,mul_assoc]
  have hsumcost : |RJ p i/n-U|≤(Ce*(Cu+Cq))*w p/n := by
    calc
      _ ≤ (Ce/n)*U := hsumabs
      _ ≤ (Ce/n)*((Cu+Cq)*w p) :=
        mul_le_mul_of_nonneg_left hU (div_nonneg hCe.le hn.le)
      _ = _ := by ring
  change |RJ p i/n-IR|≤C*w p/n
  calc
    _ ≤ |RJ p i/n-U|+|U-IR| := abs_sub_le _ _ _
    _ = |RJ p i/n-U|+|IR-U| := by rw [abs_sub_comm U IR]
    _ ≤ (Ce*(Cu+Cq))*w p/n+Cq*w p/n := add_le_add hsumcost hqS
    _ = _ := by dsimp only [C]; ring


private theorem actual_grid_order_strict (p : CurieWeiss.Physical.Parameters)
    (j k : ℕ) (hkj : k < j) :
    CurieWeiss.edgeMidpoint p.N k < CurieWeiss.magnetization p.N j := by
  have hn : (0:ℝ) < p.N := Nat.cast_pos.mpr p.N_pos
  have hj : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hkj
  calc
    _ = (2*(k:ℝ)+1)/(p.N:ℝ)-1 := by
      unfold CurieWeiss.edgeMidpoint CurieWeiss.magnetization
      ring
    _ < (2*(j:ℝ))/(p.N:ℝ)-1 := sub_lt_sub_right
      (div_lt_div_of_pos_right (by linarith only [hj]) hn) 1
    _ = _ := rfl

private theorem actual_jump_ordered_deficit_split
    (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p) (t : ℝ) :
    let w : ℕ→ℝ := fun j => CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p*
      CurieWeiss.stateWeight p.N j (CurieWeiss.Physical.beta p)
    let r : ℕ→ℝ := fun k => CurieWeiss.Physical.Cnormal p/CurieWeiss.Physical.h p*
      CurieWeiss.edgeResistance p.N k (CurieWeiss.Physical.beta p)
    0 ≤ CurieWeiss.Physical.WJ p*CurieWeiss.Physical.RJ p i-CurieWeiss.Physical.GJ p i ∧
    CurieWeiss.Physical.WJ p*CurieWeiss.Physical.RJ p i-CurieWeiss.Physical.GJ p i ≤
      CurieWeiss.Physical.WJ p *
        (∑ k ∈ (Finset.Ico i.val.val (CurieWeiss.Physical.b p)).filter
          (fun k => CurieWeiss.edgeMidpoint p.N k < t), r k) +
      CurieWeiss.Physical.RJ p i *
        (∑ j ∈ (Finset.range (CurieWeiss.Physical.b p)).filter
          (fun j => t < CurieWeiss.magnetization p.N j), w j) := by
  classical
  intro w r
  let b := CurieWeiss.Physical.b p
  let I := Finset.Ico i.val.val b
  let J := (Finset.range b).filter (fun j => t < CurieWeiss.magnetization p.N j)
  let L := I.filter (fun k => CurieWeiss.edgeMidpoint p.N k < t)
  let W := CurieWeiss.massBefore w b
  let R := CurieWeiss.resistanceTotal r b i.val.val
  have hb : b ≤ p.N := Nat.div_le_self p.N 2
  have hw (j : ℕ) (hj : j < b) : 0 ≤ w j :=
    (mul_pos (CurieWeiss.Physical.normalized_speed_factor_pos p)
      (CurieWeiss.stateWeight_pos p.N j (CurieWeiss.Physical.beta p) (by omega))).le
  have hr (k : ℕ) (hk : k ∈ I) : 0 ≤ r k :=
    (mul_pos (CurieWeiss.Physical.normalized_scale_factor_pos p)
      (CurieWeiss.edgeResistance_pos p.N k (CurieWeiss.Physical.beta p)
        ((Finset.mem_Ico.mp hk).2.trans_le hb))).le
  have hT : 0 ≤ ∑ j∈J,w j := Finset.sum_nonneg (fun j hj => hw j
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have hdef : CurieWeiss.Physical.WJ p*CurieWeiss.Physical.RJ p i-CurieWeiss.Physical.GJ p i =
      ∑ k∈I,r k*(W-CurieWeiss.prefixMass w k) :=
    CurieWeiss.weighted_mass_deficit_identity r w b i.val.val
  have hnon : 0 ≤ ∑ k∈I,r k*(W-CurieWeiss.prefixMass w k) := by
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (hr k hk) (CurieWeiss.mass_deficit_bounds w b k
      (Finset.mem_Ico.mp hk).2 hw).1
  have hpoint (k : ℕ) (hk : k∈I) :
      r k*(W-CurieWeiss.prefixMass w k) ≤
        (if k∈L then r k*W else 0) + r k*(∑ j∈J,w j) := by
    by_cases hleft : CurieWeiss.edgeMidpoint p.N k < t
    · have hm := (CurieWeiss.mass_deficit_bounds w b k (Finset.mem_Ico.mp hk).2 hw).2
      have hkl : k∈L := Finset.mem_filter.mpr ⟨hk,hleft⟩
      rw [if_pos hkl]
      have hpos := mul_nonneg (hr k hk) hT
      exact (mul_le_mul_of_nonneg_left hm (hr k hk)).trans (le_add_of_nonneg_right hpos)
    · have hkl : k∉L := by simpa only [L,Finset.mem_filter,hk,true_and] using hleft
      rw [if_neg hkl,zero_add]
      have hsub : Finset.Ico (k+1) b ⊆ J := by
        intro j hj
        have hjb := (Finset.mem_Ico.mp hj).2
        have hkj : k < j := by have h := (Finset.mem_Ico.mp hj).1; omega
        have ht : t < CurieWeiss.magnetization p.N j :=
          (le_of_not_gt hleft).trans_lt (actual_grid_order_strict p j k hkj)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjb,ht⟩
      have hm : W-CurieWeiss.prefixMass w k ≤ ∑ j∈J,w j := by
        rw [CurieWeiss.massBefore_sub_prefix w b k (Finset.mem_Ico.mp hk).2]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j hj _ => hw j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      exact mul_le_mul_of_nonneg_left hm (hr k hk)
  have hsum := Finset.sum_le_sum hpoint
  have hfilter : (∑ k∈I,if k∈L then r k*W else 0) = ∑ k∈L,r k*W := by
    rw [←Finset.sum_filter]
    congr 1
    ext k
    simp only [L,Finset.mem_filter]
    constructor
    · rintro ⟨ha,_,hb⟩; exact ⟨ha,hb⟩
    · rintro ⟨ha,hb⟩; exact ⟨ha,ha,hb⟩
  have halg : (∑ k∈I,((if k∈L then r k*W else 0)+r k*(∑ j∈J,w j))) =
      W*(∑ k∈L,r k)+R*(∑ j∈J,w j) := by
    rw [Finset.sum_add_distrib,hfilter,←Finset.sum_mul,←Finset.sum_mul]
    change (∑ k∈L,r k)*W+R*(∑ j∈J,w j)=_
    ring
  rw [halg] at hsum
  rw [hdef]
  exact ⟨hnon,hsum⟩

/- UNCOMPILED PROOF PREPARATION ONLY. No production edits or compiler use.
   Insert inside Provider.JointGreenComparison. Source cw-common central well
   lattice matching; actual selected states, exact uncut reference, actual Q.
   No old DiscreteComparison/central-main result and no new source premise.
   Constants are chosen before p; a proved nearest-state existence theorem is
   used only to instantiate already-proved quadrature/reference bounds. -/

open CurieWeiss.Physical

private theorem physical_position_injective (p : Parameters) :
    Function.Injective (position p) := by
  intro a b hab
  apply Fin.ext
  have hn : (p.N:ℝ)≠0 := (Nat.cast_pos.mpr p.N_pos : (0:ℝ)<p.N).ne'
  change 2*(a.val:ℝ)/(p.N:ℝ)-1=2*(b.val:ℝ)/(p.N:ℝ)-1 at hab
  have hh : (a.val:ℝ)=(b.val:ℝ) := by
    field_simp [hn] at hab
    linarith only [hab]
  exact_mod_cast hh

/-- Recover the actual selected-state membership for ANY valid quadrature block.
This adds a new helper, rather than strengthening the previously proved type. -/
private theorem completeWellRegion_interval_identifies_indices
    (p : Parameters) (hK : 1≤K p) (lo hi : State p) (hle : lo≤hi)
    (hQ : completeWellRegion p=
      Icc (position p lo-h p/2) (position p hi+h p/2)) :
    ∀ k : State p, k∈completeWellIndices p ↔ lo≤k ∧ k≤hi := by
  obtain ⟨a,b,ha,hb,hab,hiff,hQ0⟩ := completeWellRegion_block p hK
  have hh : 0≤h p := (h_pos p).le
  have hpos : position p lo≤position p hi :=
    CurieWeiss.magnetization_monotone p.N p.N_pos hle
  have hpos0 : position p a≤position p b :=
    CurieWeiss.magnetization_monotone p.N p.N_pos hab
  have hLR : position p lo-h p/2≤position p hi+h p/2 := by linarith only [hpos,hh]
  have hLR0 : position p a-h p/2≤position p b+h p/2 := by linarith only [hpos0,hh]
  have hleft : position p lo-h p/2=position p a-h p/2 := by
    have hl : position p lo-h p/2∈completeWellRegion p := by
      rw [hQ]
      exact ⟨le_rfl,hLR⟩
    have hl0 : position p a-h p/2∈completeWellRegion p := by
      rw [hQ0]
      exact ⟨le_rfl,hLR0⟩
    rw [hQ0] at hl
    rw [hQ] at hl0
    exact le_antisymm hl0.1 hl.1
  have hright : position p hi+h p/2=position p b+h p/2 := by
    have hr : position p hi+h p/2∈completeWellRegion p := by
      rw [hQ]
      exact ⟨hLR,le_rfl⟩
    have hr0 : position p b+h p/2∈completeWellRegion p := by
      rw [hQ0]
      exact ⟨hLR0,le_rfl⟩
    rw [hQ0] at hr
    rw [hQ] at hr0
    exact le_antisymm hr.2 hr0.2
  have hlo : lo=a := physical_position_injective p (by linarith only [hleft])
  have hhi : hi=b := physical_position_injective p (by linarith only [hright])
  simpa only [hlo,hhi] using hiff

private theorem completeWellIndices_sum_to_nat
    (p : Parameters) (lo hi : State p)
    (hiff : ∀ k : State p, k∈completeWellIndices p ↔ lo≤k ∧ k≤hi)
    (f : ℝ→ℝ) :
    (∑ k∈completeWellIndices p,f (position p k))=
      ∑ k∈Finset.Ico lo.val (hi.val+1),f (CurieWeiss.magnetization p.N k) := by
  classical
  refine Finset.sum_bij (fun k _=>k.val) ?_ ?_ ?_ ?_
  · intro k hk
    have hm := (hiff k).mp hk
    exact Finset.mem_Ico.mpr ⟨hm.1,by have hhi : k.val≤hi.val:=hm.2; omega⟩
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    have hjb := Finset.mem_Ico.mp hj
    have hlegal : j<p.N+1 := by have hhi:=hi.isLt; omega
    let k : State p := ⟨j,hlegal⟩
    refine ⟨k,(hiff k).mpr ⟨hjb.1,?_⟩,rfl⟩
    change j≤hi.val
    omega
  · intro k hk
    rfl

private theorem actual_discrete_central_well_mass_matching :
    ∃ C K0 : ℝ, 0<C ∧ 1≤K0 ∧ ∀ p : Parameters, K0≤K p →
      let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹*
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))
      |Real.exp ((p.N:ℝ)*wellF p)*(∑ k∈completeWellIndices p,omega p k)-
        (∫ x in completeWellRegion p,gW x)|≤C*w p/(p.N:ℝ) := by
  classical
  obtain ⟨Cs,hCs,hstate⟩ := state_stirling_matching
  obtain ⟨Cq,Kq,hCq,hKq,hquad⟩ := actual_both_quadrature_costs
  obtain ⟨Cu,hCu,hupper⟩ := actual_reference_pair_integral_upper
  let C := Cs*(Cu+Cq)+Cq
  refine ⟨C,Kq,by dsimp only [C]; positivity,hKq,?_⟩
  intro p hp gW
  have hK : 1≤K p := hKq.trans hp
  obtain ⟨i⟩ := initial_nonempty p
  let n : ℝ := p.N
  let Z := Real.exp (n*wellF p)
  let U := h p*∑ k∈completeWellIndices p,gW (position p k)
  let IW := ∫ x in completeWellRegion p,gW x
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (p.N:ℝ)
    exact_mod_cast p.N_pos
  have hh : 0<h p := h_pos p
  have hw : 0<w p := w_pos p
  have hZ : 0<Z := Real.exp_pos _
  obtain ⟨lo,hi,hle,hQ,hq⟩ := hquad p i hp
  have hiff := completeWellRegion_interval_identifies_indices p hK lo hi hle hQ
  have hsum := completeWellIndices_sum_to_nat p lo hi hiff gW
  have hqW : |IW-U|≤Cq*w p/n := by
    change |IW-h p*(∑ k∈completeWellIndices p,gW (position p k))|≤_
    rw [hsum]
    exact hq.2.2.1
  have hIW : IW≤Cu*w p := (hupper p i hK).1
  have hqsmall : Cq*w p/n≤Cq*w p := by
    apply (div_le_iff₀ hn).2
    have h := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hCq.le hw.le)
    simpa only [mul_one] using h
  have hU : U≤(Cu+Cq)*w p := by
    have h := (abs_le.mp hqW).1
    nlinarith only [h,hIW,hqsmall]
  have hpoint (k : State p) (hk : k∈completeWellIndices p) :
      |Z*omega p k-h p*gW (position p k)|≤(Cs/n)*(h p*gW (position p k)) := by
    let x := position p k
    let A := (Real.sqrt (1-x^2))⁻¹
    let F := CurieWeiss.entropyPotential (beta p) x
    let D := h p*A*Real.exp (-(n*F))
    have hsel := (completeWellIndices_mem_iff p k).mp hk
    have hr := Real.sqrt_nonneg p.delta
    have hwindow : |x+s p|≤Real.sqrt p.delta/3 := by
      change |position p k+s p|≤_
      linarith only [hsel,hr]
    have hxhalf : |x|≤1/2 := (CurieWeiss.Hybrid.well_window_is_central p x hwindow).le
    have hxsq : x^2≤1/4 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) hxhalf 2
      rw [sq_abs] at h
      norm_num at h
      exact h
    have hR : 0<Real.sqrt (1-x^2) := Real.sqrt_pos.mpr (by linarith only [hxsq])
    have hA : 0<A := inv_pos.mpr hR
    have hD : 0<D := by dsimp only [D]; positivity
    have he : |omega p k/D-1|≤Cs/n := (hstate p k hxhalf).2
    have hexp : Z*Real.exp (-(n*F))=Real.exp (-(n*(F-wellF p))) := by
      dsimp only [Z]
      rw [←Real.exp_add]
      congr 1
      ring
    have href : Z*D=h p*gW x := by
      change Z*(h p*A*Real.exp (-(n*F)))=
        h p*(A*Real.exp (-(n*(F-wellF p))))
      calc
        _ = h p*A*(Z*Real.exp (-(n*F))) := by ring
        _ = _ := by rw [hexp]; ring
    have hdiff : Z*omega p k-h p*gW x=(Z*D)*(omega p k/D-1) := by
      rw [←href]
      field_simp [hD.ne']
    change |Z*omega p k-h p*gW x|≤(Cs/n)*(h p*gW x)
    rw [hdiff,abs_mul,abs_of_pos (mul_pos hZ hD)]
    exact (mul_le_mul_of_nonneg_left he (mul_pos hZ hD).le).trans_eq
      (by rw [href]; ring)
  have hdiffsum : Z*(∑ k∈completeWellIndices p,omega p k)-U=
      ∑ k∈completeWellIndices p,(Z*omega p k-h p*gW (position p k)) := by
    dsimp only [U]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_sub_distrib]
  have hsumcost : |Z*(∑ k∈completeWellIndices p,omega p k)-U|≤
      (Cs*(Cu+Cq))*w p/n := by
    have hraw : |Z*(∑ k∈completeWellIndices p,omega p k)-U|≤(Cs/n)*U := by
      rw [hdiffsum]
      calc
        _ ≤ ∑ k∈completeWellIndices p,|Z*omega p k-h p*gW (position p k)| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le (completeWellIndices p)
            (fun k => Z*omega p k-h p*gW (position p k))
        _ ≤ ∑ k∈completeWellIndices p,(Cs/n)*(h p*gW (position p k)) :=
          Finset.sum_le_sum hpoint
        _ = (Cs/n)*U := by
          dsimp only [U]
          simp only [Finset.mul_sum,mul_assoc]
    exact (hraw.trans (mul_le_mul_of_nonneg_left hU (div_nonneg hCs.le hn.le))).trans_eq
      (by ring)
  change |Z*(∑ k∈completeWellIndices p,omega p k)-IW|≤C*w p/n
  calc
    _ ≤ |Z*(∑ k∈completeWellIndices p,omega p k)-U|+|U-IW| := abs_sub_le _ _ _
    _ = |Z*(∑ k∈completeWellIndices p,omega p k)-U|+|IW-U| := by rw [abs_sub_comm U IW]
    _ ≤ (Cs*(Cu+Cq))*w p/n+Cq*w p/n := add_le_add hsumcost hqW
    _ = _ := by dsimp only [C]; ring

-- NEW INDEPENDENTLY REDERIVED PREPARATION, 2026-12-15.
-- This is not the recovered/original lost temporary file.
-- UNCOMPILED. Root sole compiler. No production Lean source was edited.
-- All dependencies below are already in the approved JointGreenComparison prefix.
-- Source: CW_comparison_proof.tex338–350 (cw-remote), 394–402 (cw-common).

private theorem discrete_tail_normalization (p : CurieWeiss.Physical.Parameters) :
    (p.N:ℝ)*(CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N =
      Real.sqrt (2*Real.pi*(p.N:ℝ)) ∧
    (p.N:ℝ)*(CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N ≤
      Real.sqrt (2*Real.pi)*Real.sqrt (p.N:ℝ) := by
  let n:ℝ:=p.N
  let R:ℝ:=n*(CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hN0 : (p.N:ℝ) ≠ 0 := (Nat.cast_pos.mpr p.N_pos : (0:ℝ)<p.N).ne'
  have hP:(2:ℝ)^p.N≠0:=ne_of_gt (pow_pos (by norm_num) _)
  have ha:0<2/(Real.pi*n):=div_pos (by norm_num) (mul_pos Real.pi_pos hn)
  have hs:0<Real.sqrt (2/(Real.pi*n)):=Real.sqrt_pos.mpr ha
  have hR:R=2/Real.sqrt (2/(Real.pi*n)):=by
    dsimp only [R,CurieWeiss.Physical.h,CurieWeiss.Physical.Cnormal,n]
    field_simp [hP,hn.ne',hN0] <;>ring
  have hR0:0≤R:=by rw [hR];positivity
  have hRsq:R^2=2*Real.pi*n:=by
    rw [hR,div_pow,Real.sq_sqrt ha.le]
    field_simp [Real.pi_ne_zero,hn.ne'] <;>ring
  have hrad:0≤2*Real.pi*n:=by positivity
  have hright:=Real.sq_sqrt hrad
  have hright0:=Real.sqrt_nonneg (2*Real.pi*n)
  have hnroot:=Real.sq_sqrt hn.le
  have hnroot0:=Real.sqrt_nonneg n
  change R=Real.sqrt (2*Real.pi*n) ∧ R≤Real.sqrt (2*Real.pi)*Real.sqrt n
  have heq : R=Real.sqrt (2*Real.pi*n) := by
    nlinarith only [hRsq,hR0,hright,hright0]
  refine ⟨heq,?_⟩
  rw [heq,Real.sqrt_mul (by positivity : (0:ℝ)≤2*Real.pi)]


private theorem actual_central_weight_gaussian :
    ∃ A:ℝ,0<A ∧ ∀ (p:CurieWeiss.Physical.Parameters) (k:CurieWeiss.Physical.State p),
      |CurieWeiss.Physical.position p k|≤1/2 → CurieWeiss.Physical.position p k≤0 →
      Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellF p)*CurieWeiss.Physical.omega p k ≤
        A*CurieWeiss.Physical.h p*Real.exp (-((p.N:ℝ)*p.delta*
          (CurieWeiss.Physical.position p k+CurieWeiss.Physical.s p)^2/6)) := by
  obtain ⟨Cs,hCs,hmatch⟩:=CurieWeiss.Physical.state_stirling_matching
  refine ⟨2*(1+Cs),by positivity,?_⟩
  intro p k hx hx0
  let x:=CurieWeiss.Physical.position p k
  let n:ℝ:=p.N
  let A:ℝ:=(Real.sqrt (1-x^2))⁻¹
  let F:ℝ→ℝ:=CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p)
  let D:ℝ:=CurieWeiss.Physical.h p*A*Real.exp (-(n*F x))
  let e:ℝ:=Real.exp (n*CurieWeiss.Physical.wellF p)
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (p.N:ℝ)
    exact_mod_cast p.N_pos
  have hh:=CurieWeiss.Physical.h_pos p
  have hx2:x^2≤1/4:=by
    have hp:=pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hp
    norm_num at hp
    exact hp
  have hrad:0<1-x^2:=by linarith only [hx2]
  have hsqrt:=Real.sq_sqrt hrad.le
  have hsqrt0:=Real.sqrt_nonneg (1-x^2)
  have hA0:0<A:=inv_pos.mpr (Real.sqrt_pos.mpr hrad)
  have hA2:A≤2:=by
    change (Real.sqrt (1-x^2))⁻¹ ≤ 2
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hrad)).2
    nlinarith only [hsqrt,hsqrt0,hx2]
  have hD:0<D:=mul_pos (mul_pos hh hA0) (Real.exp_pos _)
  have hr:|CurieWeiss.Physical.omega p k/D-1|≤Cs/n:=(hmatch p k hx).2
  have hCsN:Cs/n≤Cs:=by
    apply (div_le_iff₀ hn).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn1 hCs.le
  have hratio:CurieWeiss.Physical.omega p k/D≤1+Cs:=by
    have hh:=(abs_le.mp hr).2
    linarith only [hh,hCsN]
  have hweight:CurieWeiss.Physical.omega p k≤(1+Cs)*D:=(div_le_iff₀ hD).mp hratio
  have hexp:e*Real.exp (-(n*F x))=Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p)))):=by
    rw [←Real.exp_add]
    congr 1
    change n*F (CurieWeiss.Physical.s p)+ -(n*F x)=_
    ring
  have hgap:=CurieWeiss.Physical.entropy_well_envelope p x
    (CurieWeiss.Physical.position_bounds p k).1 hx0
  have hgap':Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p))))≤
      Real.exp (-(n*p.delta*(x+CurieWeiss.Physical.s p)^2/6)):=by
    convert hgap using 1 <;>congr 1 <;>ring
  change e*CurieWeiss.Physical.omega p k≤2*(1+Cs)*CurieWeiss.Physical.h p*_
  calc
    _ ≤ e*((1+Cs)*D):=mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le
    _ = ((1+Cs)*CurieWeiss.Physical.h p*A)*Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p)))):=by
      dsimp only [D]
      calc
        _ = ((1+Cs)*CurieWeiss.Physical.h p*A)*(e*Real.exp (-(n*F x))):=by ring
        _ = _:=by rw [hexp]
    _ ≤ (2*(1+Cs)*CurieWeiss.Physical.h p)*Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p)))):=by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hm:=mul_le_mul_of_nonneg_left hA2
        (mul_nonneg (by positivity:0≤1+Cs) hh.le)
      nlinarith only [hm]
    _ ≤ _:=mul_le_mul_of_nonneg_left hgap' (by positivity)

private theorem discrete_tail_exponent_split (p:CurieWeiss.Physical.Parameters)
    (d:ℝ) (hd:Real.sqrt p.delta/4≤|d|) :
    Real.exp (-((p.N:ℝ)*p.delta*d^2/6))≤
      Real.exp (-CurieWeiss.Physical.K p/192)*
        Real.exp (-(1/12:ℝ)*d^2/CurieWeiss.Physical.w p^2) := by
  have hn:0<(p.N:ℝ):=Nat.cast_pos.mpr p.N_pos
  have hnd:0<(p.N:ℝ)*p.delta:=mul_pos hn p.delta_pos
  have hw2:CurieWeiss.Physical.w p^2=1/((p.N:ℝ)*p.delta):=by
    unfold CurieWeiss.Physical.w
    rw [one_div_pow,Real.sq_sqrt hnd.le]
  have hwi:1/CurieWeiss.Physical.w p^2=(p.N:ℝ)*p.delta:=by rw [hw2,one_div_one_div]
  have hp:=pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg p.delta) (by norm_num:(0:ℝ)≤4)) hd 2
  rw [sq_abs] at hp
  have hr2:=Real.sq_sqrt p.delta_pos.le
  have hdist:p.delta≤16*d^2:=by nlinarith only [hp,hr2]
  have hm:=mul_le_mul_of_nonneg_left hdist hnd.le
  have hrewrite:-(1/12:ℝ)*d^2/CurieWeiss.Physical.w p^2=
      (-(1/12:ℝ)*d^2)*((p.N:ℝ)*p.delta):=by
    calc
      _ = (-(1/12:ℝ)*d^2)*(1/CurieWeiss.Physical.w p^2):=div_eq_mul_one_div _ _
      _ = _:=by rw [hwi]
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hrewrite]
  unfold CurieWeiss.Physical.K
  nlinarith only [hm]

private theorem actual_grid_outside_well_gaussian :
    ∃ M:ℝ,0<M ∧ ∀ p:CurieWeiss.Physical.Parameters,1≤CurieWeiss.Physical.K p →
      CurieWeiss.Physical.h p*
        (∑ k∈(Finset.range (CurieWeiss.Physical.b p)).filter
          (fun k=>Real.sqrt p.delta/4< |CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p|),
          Real.exp (-((p.N:ℝ)*p.delta*(CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p)^2/6)))≤
        M*CurieWeiss.Physical.w p*Real.exp (-CurieWeiss.Physical.K p/192) := by
  obtain ⟨M,hM,hgrid⟩:=CurieWeiss.Physical.gaussian_shifted_grid_sum (1/12:ℝ) (by norm_num)
  refine ⟨M,hM,?_⟩
  intro p hK
  let I:Finset ℕ:=(Finset.range (CurieWeiss.Physical.b p)).filter
    (fun k=>Real.sqrt p.delta/4< |CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p|)
  let G:ℕ→ℝ:=fun k=>Real.exp (-(1/12:ℝ)*
    (CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p)^2/CurieWeiss.Physical.w p^2)
  let E:ℝ:=Real.exp (-CurieWeiss.Physical.K p/192)
  have hh:=CurieWeiss.Physical.h_pos p
  have hsum:=hgrid (-CurieWeiss.Physical.s p) (-1) (CurieWeiss.Physical.h p)
    (CurieWeiss.Physical.w p) hh (CurieWeiss.Physical.w_pos p)
    (CurieWeiss.Physical.h_div_w_le_one p hK) (CurieWeiss.Physical.b p)
  have hx(k:ℕ):(-1:ℝ)+CurieWeiss.Physical.h p*(k:ℝ)-(-CurieWeiss.Physical.s p)=
      CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p:=by
    unfold CurieWeiss.Physical.h CurieWeiss.magnetization
    ring
  simp_rw [hx] at hsum
  change CurieWeiss.Physical.h p*(∑k∈Finset.range (CurieWeiss.Physical.b p),G k)≤
    M*CurieWeiss.Physical.w p at hsum
  have hsubset:(∑k∈I,G k)≤∑k∈Finset.range (CurieWeiss.Physical.b p),G k:=by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro k _ _
    exact (Real.exp_pos _).le
  calc
    _ ≤ CurieWeiss.Physical.h p*(∑k∈I,E*G k):=by
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro k hk
      exact discrete_tail_exponent_split p _ (Finset.mem_filter.mp hk).2.le
    _ = E*(CurieWeiss.Physical.h p*(∑k∈I,G k)):=by rw [←Finset.mul_sum];ring
    _ ≤ E*(CurieWeiss.Physical.h p*(∑k∈Finset.range (CurieWeiss.Physical.b p),G k)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsubset hh.le) (Real.exp_pos _).le
    _ ≤ E*(M*CurieWeiss.Physical.w p):=mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = _:=by ring

private theorem remote_sqrtN_exponential_absorption (p:CurieWeiss.Physical.Parameters) :
    Real.sqrt (2*Real.pi)*Real.sqrt (p.N:ℝ)*Real.exp (-((p.N:ℝ)/300))≤
      (600*Real.sqrt (2*Real.pi))*CurieWeiss.Physical.w p*Real.exp (-CurieWeiss.Physical.K p/768) := by
  let n:ℝ:=p.N
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hd1:p.delta≤1:=p.delta_le.trans (by norm_num)
  have hd2:p.delta^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ p.delta_pos.le hd1 2
  have hKn:CurieWeiss.Physical.K p≤n:=by
    have h:=mul_le_mul_of_nonneg_left hd2 hn.le
    simpa only [CurieWeiss.Physical.K,mul_one] using h
  have hsplit:Real.exp (-(n/300))≤Real.exp (-(n/600))*Real.exp (-CurieWeiss.Physical.K p/768):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hKn,hn]
  have he:n/600≤Real.exp (n/600):=by
    have h:=Real.add_one_le_exp (n/600)
    linarith only [h]
  have hsmall:Real.exp (-(n/600))≤600/n:=by
    calc
      _ = 1/Real.exp (n/600):=by rw [Real.exp_neg,one_div]
      _ ≤ 1/(n/600):=one_div_le_one_div_of_le (by positivity) he
      _ = _:=by field_simp [hn.ne'] <;>ring
  have hroot:Real.sqrt n≤n*CurieWeiss.Physical.w p:=by
    have hnd:0<n*p.delta:=mul_pos hn p.delta_pos
    have hle:n*p.delta≤n:=by nlinarith only [mul_le_mul_of_nonneg_left hd1 hn.le]
    have hs:=Real.sqrt_le_sqrt hle
    have hm:=mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n)
    have hs2:=Real.sq_sqrt hn.le
    change Real.sqrt n≤n*(1/Real.sqrt (n*p.delta))
    rw [mul_one_div]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hnd)).2
    nlinarith only [hm,hs2]
  have hprod:Real.sqrt n*Real.exp (-(n/600))≤600*CurieWeiss.Physical.w p:=by
    calc
      _ ≤ Real.sqrt n*(600/n):=mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg n)
      _ ≤ (n*CurieWeiss.Physical.w p)*(600/n):=mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = _:=by field_simp [hn.ne'] <;>ring
  calc
    _ ≤ Real.sqrt (2*Real.pi)*Real.sqrt n*(Real.exp (-(n/600))*Real.exp (-CurieWeiss.Physical.K p/768)):=
      mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = Real.sqrt (2*Real.pi)*(Real.sqrt n*Real.exp (-(n/600)))*Real.exp (-CurieWeiss.Physical.K p/768):=by ring
    _ ≤ Real.sqrt (2*Real.pi)*(600*CurieWeiss.Physical.w p)*Real.exp (-CurieWeiss.Physical.K p/768):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    _ = _:=by ring

private theorem actual_remote_weight_pointwise (p:CurieWeiss.Physical.Parameters)
    (k:CurieWeiss.Physical.State p) (hx:CurieWeiss.Physical.position p k≤ -1/2) :
    Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellF p)*CurieWeiss.Physical.omega p k ≤
      (CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N*
        Real.exp (-((p.N:ℝ)/300)) := by
  let n:ℝ:=p.N
  let x:=CurieWeiss.Physical.position p k
  let F:ℝ→ℝ:=CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p)
  let e:ℝ:=Real.exp (n*CurieWeiss.Physical.wellF p)
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hfac:=CurieWeiss.Physical.normalized_speed_factor_pos p
  have hw:=CurieWeiss.Physical.actual_stateWeight_entropy_upper p.N k.val
    (CurieWeiss.Physical.beta p) (Nat.le_of_lt_succ k.isLt)
  have hgap:=CurieWeiss.Physical.entropy_remote_gap p x
    (CurieWeiss.Physical.position_bounds p k).1 hx
  have hexp:e*Real.exp (-(n*F x))=Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p)))):=by
    rw [←Real.exp_add]
    congr 1
    change n*F (CurieWeiss.Physical.s p)+ -(n*F x)=_
    ring
  have hgap':Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p))))≤Real.exp (-(n/300)):=by
    apply Real.exp_le_exp.mpr
    have hm:=mul_le_mul_of_nonneg_left hgap hn.le
    change n*(1/300)≤n*(F x-F (CurieWeiss.Physical.s p)) at hm
    nlinarith only [hm]
  change e*((CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*
    CurieWeiss.stateWeight p.N k.val (CurieWeiss.Physical.beta p))≤_
  calc
    _ ≤ e*((CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*
      ((2:ℝ)^p.N*Real.exp (-(n*F x)))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hfac.le) (Real.exp_pos _).le
    _ = ((CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N)*
      Real.exp (-(n*(F x-F (CurieWeiss.Physical.s p)))):=by
        calc
          _ = ((CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N)*
            (e*Real.exp (-(n*F x))):=by ring
          _ = _:=by rw [hexp]
    _ ≤ _:=mul_le_mul_of_nonneg_left hgap' (by positivity)

private theorem actual_discrete_centered_well_tail :
    ∃ C c K0:ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    ∀ p:CurieWeiss.Physical.Parameters,K0≤CurieWeiss.Physical.K p →
      Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellF p)*
        (∑ k∈(Finset.range (CurieWeiss.Physical.b p)).filter
          (fun k=>Real.sqrt p.delta/4< |CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p|),
          (CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*
            CurieWeiss.stateWeight p.N k (CurieWeiss.Physical.beta p))≤
        C*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p) := by
  classical
  obtain ⟨A,hA,hcentral⟩:=actual_central_weight_gaussian
  obtain ⟨M,hM,hgaussian⟩:=actual_grid_outside_well_gaussian
  refine ⟨A*M+(600*Real.sqrt (2*Real.pi)),1/768,1,by positivity,by norm_num,le_rfl,?_⟩
  intro p hK
  let n:ℝ:=p.N
  let I:Finset ℕ:=(Finset.range (CurieWeiss.Physical.b p)).filter
    (fun k=>Real.sqrt p.delta/4< |CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p|)
  let Cen:=I.filter (fun k=>(-1/2:ℝ)≤CurieWeiss.magnetization p.N k)
  let Rem:=I.filter (fun k=>CurieWeiss.magnetization p.N k<(-1/2:ℝ))
  let e:ℝ:=Real.exp (n*CurieWeiss.Physical.wellF p)
  let f:ℕ→ℝ:=fun k=>e*((CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*
    CurieWeiss.stateWeight p.N k (CurieWeiss.Physical.beta p))
  let G:ℕ→ℝ:=fun k=>Real.exp (-(n*p.delta*
    (CurieWeiss.magnetization p.N k+CurieWeiss.Physical.s p)^2/6))
  let P:ℝ:=(CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*(2:ℝ)^p.N
  let ER:ℝ:=Real.exp (-(n/300))
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hh:=CurieWeiss.Physical.h_pos p
  have hw:=CurieWeiss.Physical.w_pos p
  have hbN:CurieWeiss.Physical.b p≤p.N:=Nat.div_le_self p.N 2
  have hindex (k:ℕ)(hk:k∈I):k<CurieWeiss.Physical.b p:=
    Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hcent_point (k:ℕ)(hk:k∈Cen):f k≤(A*CurieWeiss.Physical.h p)*G k:=by
    have hkI: k∈I:=(Finset.mem_filter.mp hk).1
    have hkB:=hindex k hkI
    have hkN:k<p.N+1:=by omega
    let K:CurieWeiss.Physical.State p:=⟨k,hkN⟩
    have hneg:CurieWeiss.Physical.position p K<0:=
      (CurieWeiss.Physical.position_neg_iff_lt_b p K).2 hkB
    have hlow:(-1/2:ℝ)≤CurieWeiss.Physical.position p K:=(Finset.mem_filter.mp hk).2
    have habs:|CurieWeiss.Physical.position p K|≤1/2:=
      abs_le.mpr ⟨by linarith only [hlow],hneg.le.trans (by norm_num)⟩
    exact hcentral p K habs hneg.le
  have hCsub:(∑k∈Cen,G k)≤∑k∈I,G k:=by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro k _ _
    exact (Real.exp_pos _).le
  have hCsum:(∑k∈Cen,f k)≤A*M*CurieWeiss.Physical.w p*
      Real.exp (-CurieWeiss.Physical.K p/192):=by
    calc
      _ ≤ ∑k∈Cen,(A*CurieWeiss.Physical.h p)*G k:=Finset.sum_le_sum hcent_point
      _ = (A*CurieWeiss.Physical.h p)*(∑k∈Cen,G k):=by rw [Finset.mul_sum]
      _ ≤ (A*CurieWeiss.Physical.h p)*(∑k∈I,G k):=
        mul_le_mul_of_nonneg_left hCsub (mul_nonneg hA.le hh.le)
      _ = A*(CurieWeiss.Physical.h p*(∑k∈I,G k)):=by ring
      _ ≤ A*(M*CurieWeiss.Physical.w p*Real.exp (-CurieWeiss.Physical.K p/192)):=
        mul_le_mul_of_nonneg_left (hgaussian p hK) hA.le
      _ = _:=by ring
  have hremote_point(k:ℕ)(hk:k∈Rem):f k≤P*ER:=by
    have hkI:k∈I:=(Finset.mem_filter.mp hk).1
    have hkB:=hindex k hkI
    have hkN:k<p.N+1:=by omega
    let K:CurieWeiss.Physical.State p:=⟨k,hkN⟩
    have hx:CurieWeiss.Physical.position p K≤ -1/2:=(Finset.mem_filter.mp hk).2.le
    exact actual_remote_weight_pointwise p K hx
  have hRemRange:Rem⊆Finset.range (CurieWeiss.Physical.b p):=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hcardNat:Rem.card≤p.N:=by
    calc
      _ ≤ (Finset.range (CurieWeiss.Physical.b p)).card:=Finset.card_le_card hRemRange
      _ = CurieWeiss.Physical.b p:=Finset.card_range _
      _ ≤ p.N:=hbN
  have hcard:(Rem.card:ℝ)≤n:=by
    change (Rem.card:ℝ) ≤ (p.N:ℝ)
    exact_mod_cast hcardNat
  have hPnon:0≤P:=by
    dsimp only [P]
    exact mul_nonneg (CurieWeiss.Physical.normalized_speed_factor_pos p).le (by positivity)
  have hnorm:n*P≤Real.sqrt (2*Real.pi)*Real.sqrt n:=by
    have h:=(discrete_tail_normalization p).2
    convert h using 1 <;>dsimp only [P,n] <;>ring
  have hRsum:(∑k∈Rem,f k)≤(600*Real.sqrt (2*Real.pi))*CurieWeiss.Physical.w p*
      Real.exp (-CurieWeiss.Physical.K p/768):=by
    calc
      _ ≤ ∑k∈Rem,P*ER:=Finset.sum_le_sum hremote_point
      _ = (Rem.card:ℝ)*(P*ER):=by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ n*(P*ER):=mul_le_mul_of_nonneg_right hcard (mul_nonneg hPnon (Real.exp_pos _).le)
      _ = (n*P)*ER:=by ring
      _ ≤ (Real.sqrt (2*Real.pi)*Real.sqrt n)*ER:=mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
      _ ≤ _:=remote_sqrtN_exponential_absorption p
  have hsplit:(∑k∈I,f k)=(∑k∈Cen,f k)+(∑k∈Rem,f k):=by
    symm
    simpa only [Cen,Rem,not_le] using
      (Finset.sum_filter_add_sum_filter_not I (fun k=>(-1/2:ℝ)≤CurieWeiss.magnetization p.N k) f)
  have hE:Real.exp (-CurieWeiss.Physical.K p/192)≤
      Real.exp (-(1/768:ℝ)*CurieWeiss.Physical.K p):=by
    apply Real.exp_le_exp.mpr
    nlinarith only [hK]
  have hCsum':(∑k∈Cen,f k)≤A*M*CurieWeiss.Physical.w p*
      Real.exp (-(1/768:ℝ)*CurieWeiss.Physical.K p):=
    hCsum.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hRsum':(∑k∈Rem,f k)≤(600*Real.sqrt (2*Real.pi))*CurieWeiss.Physical.w p*
      Real.exp (-(1/768:ℝ)*CurieWeiss.Physical.K p):=by
    convert hRsum using 1 <;>congr 1 <;>ring
  change e*(∑k∈I,(CurieWeiss.Physical.h p/CurieWeiss.Physical.Cnormal p)*
    CurieWeiss.stateWeight p.N k (CurieWeiss.Physical.beta p))≤_
  rw [Finset.mul_sum]
  change (∑k∈I,f k)≤_
  rw [hsplit]
  nlinarith only [hCsum',hRsum']

-- Status: proposed COMPLETE proof text, UNCOMPILED, no checked theorem claim.
-- Uses only approved genuine lower-level Stirling/entropy/root/grid components.
-- Constants: c=1/768, K0=1, C=A*M+(600*Real.sqrt (2*Real.pi)), all before p.
-- Raw Nat weights above equal omega on every k∈range(b); no fallback body.
-- Strict outside /4 filter retains every boundary-tie state in the selected set.
-- Independent rederivation dated2026-12-15; not recovery of the lost preparation.

/- UNCOMPILED PRIVATE ASSEMBLY PREPARATION ONLY. Root is sole compiler.
   Source cw-common: actual complete selected-state mass plus the actual strict
   outside tail equals WJ, whose range excludes the absorbing index b.
   Requires the NEW central-mass and full actual-tail proofs to compile first;
   neither estimate is introduced as a source-facing hypothesis. -/

open CurieWeiss.Physical

private theorem completeWellIndices_sum_eq_central_range (p : Parameters)
    (hK : 1≤K p) :
    (∑ k∈completeWellIndices p,omega p k)=
      ∑ k∈(Finset.range (b p)).filter
        (fun k=>|CurieWeiss.magnetization p.N k+s p|≤Real.sqrt p.delta/4),
          (h p/Cnormal p)*CurieWeiss.stateWeight p.N k (beta p) := by
  classical
  refine Finset.sum_bij (fun k _=>k.val) ?_ ?_ ?_ ?_
  · intro k hk
    have hsel := (completeWellIndices_mem_iff p k).mp hk
    have hr := Real.sqrt_nonneg p.delta
    have hwide : |position p k+s p|≤Real.sqrt p.delta/3 := by
      linarith only [hsel,hr]
    have hneg : position p k<0 := (well_window_mem p hK (position p k) hwide).2
    have hkb : k.val<b p := (position_neg_iff_lt_b p k).mp hneg
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb,hsel⟩
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    obtain ⟨hjr,hcentral⟩ := Finset.mem_filter.mp hj
    have hjb := Finset.mem_range.mp hjr
    have hbN : b p≤p.N := Nat.div_le_self p.N 2
    have hjN : j<p.N+1 := by omega
    let k : State p := ⟨j,hjN⟩
    refine ⟨k,(completeWellIndices_mem_iff p k).mpr hcentral,rfl⟩
  · intro k hk
    rfl

private theorem actual_WJ_selected_outside_partition (p : Parameters)
    (hK : 1≤K p) :
    WJ p=(∑ k∈completeWellIndices p,omega p k)+
      (∑ k∈(Finset.range (b p)).filter
        (fun k=>Real.sqrt p.delta/4< |CurieWeiss.magnetization p.N k+s p|),
          (h p/Cnormal p)*CurieWeiss.stateWeight p.N k (beta p)) := by
  classical
  rw [completeWellIndices_sum_eq_central_range p hK]
  simpa only [WJ,not_le] using
    (Finset.sum_filter_add_sum_filter_not (Finset.range (b p))
      (fun k=>|CurieWeiss.magnetization p.N k+s p|≤Real.sqrt p.delta/4)
      (fun k=>(h p/Cnormal p)*CurieWeiss.stateWeight p.N k (beta p))).symm

private theorem actual_discrete_centered_well_mass_matching :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧ ∀ p : Parameters, K0≤K p →
      let gW : ℝ→ℝ := fun x => (Real.sqrt (1-x^2))⁻¹*
        Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))
      |Real.exp ((p.N:ℝ)*wellF p)*WJ p-(∫ x in completeWellRegion p,gW x)|≤
        C*w p*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  classical
  obtain ⟨Ca,Ka,hCa,hKa,hcentral⟩ := actual_discrete_central_well_mass_matching
  obtain ⟨Ct,ct,Kt,hCt,hct,hKt,htail⟩ := actual_discrete_centered_well_tail
  refine ⟨Ca+Ct,ct,max Ka Kt,add_pos hCa hCt,hct,hKa.trans (le_max_left _ _),?_⟩
  intro p hp gW
  have hKaP : Ka≤K p := (le_max_left Ka Kt).trans hp
  have hKtP : Kt≤K p := (le_max_right Ka Kt).trans hp
  have hK : 1≤K p := hKa.trans hKaP
  let n : ℝ := p.N
  let Z := Real.exp (n*wellF p)
  let A := ∑ k∈completeWellIndices p,omega p k
  let T := ∑ k∈(Finset.range (b p)).filter
    (fun k=>Real.sqrt p.delta/4< |CurieWeiss.magnetization p.N k+s p|),
      (h p/Cnormal p)*CurieWeiss.stateWeight p.N k (beta p)
  let IW := ∫ x in completeWellRegion p,gW x
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hw : 0<w p := w_pos p
  have hZ : 0≤Z := (Real.exp_pos _).le
  have hT : 0≤T := by
    apply Finset.sum_nonneg
    intro k hk
    have hkr := (Finset.mem_filter.mp hk).1
    have hkb := Finset.mem_range.mp hkr
    have hbN : b p≤p.N := Nat.div_le_self p.N 2
    have hkN : k≤p.N := by omega
    exact mul_nonneg (div_nonneg (h_pos p).le (Cnormal_pos p).le)
      (CurieWeiss.stateWeight_pos p.N k (beta p) hkN).le
  have hZT : 0≤Z*T := mul_nonneg hZ hT
  have hA : |Z*A-IW|≤Ca*w p/n := hcentral p hKaP
  have hTail : Z*T≤Ct*w p*Real.exp (-ct*K p) := htail p hKtP
  have hWJ : WJ p=A+T := actual_WJ_selected_outside_partition p hK
  have hsplit : Z*WJ p-IW=(Z*A-IW)+Z*T := by rw [hWJ]; ring
  have hsum : |Z*WJ p-IW|≤Ca*w p/n+Ct*w p*Real.exp (-ct*K p) := by
    rw [hsplit]
    calc
      _ ≤ |Z*A-IW|+|Z*T| := abs_add_le _ _
      _ = |Z*A-IW|+Z*T := by rw [abs_of_nonneg hZT]
      _ ≤ _ := add_le_add hA hTail
  change |Z*WJ p-IW|≤(Ca+Ct)*w p*(1/n+Real.exp (-ct*K p))
  calc
    _ ≤ Ca*w p/n+Ct*w p*Real.exp (-ct*K p) := hsum
    _ ≤ (Ca+Ct)*w p/n+(Ca+Ct)*w p*Real.exp (-ct*K p) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hCt] : Ca≤Ca+Ct) hw.le) hn.le
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hCa] : Ct≤Ca+Ct) hw.le)
          (Real.exp_pos _).le
    _ = _ := by ring

-- STANDARD Mathlib logarithm algebra, proof text extracted from legacy file.
-- No import/application of any historical DIRECT comparison declaration.
private theorem hybrid_abs_log_le_twice {x e : ℝ} (hx : 0 < x)
    (he : |x - 1| ≤ e) (hsmall : e ≤ 1 / 2) :
    |Real.log x| ≤ 2 * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hxhalf : 1 / 2 ≤ x := by
    have h := (abs_le.mp he).1
    linarith only [h, hsmall]
  have hup : Real.log x ≤ 2 * e := by
    have h := Real.log_le_sub_one_of_pos hx
    have h' := (abs_le.mp he).2
    linarith only [h, h', he0]
  have hlo : -(2 * e) ≤ Real.log x := by
    have hlog := Real.one_sub_inv_le_log_of_pos hx
    have hprod : x * (1 + 2 * e) ≥ 1 := by
      have h := (abs_le.mp he).1
      have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 + 2 * e)
      have hh := mul_nonneg he0 (show 0 ≤ 1 - 2 * e by linarith only [hsmall])
      nlinarith only [hmul, hh]
    have hinv : x⁻¹ ≤ 1 + 2 * e := by
      rw [← one_div, div_le_iff₀ hx]
      nlinarith only [hprod]
    linarith only [hlog, hinv]
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Exact log decomposition before quantitative estimates; original Green objects. -/
private theorem hybrid_exact_green_log_decomposition (p : Parameters) (i : Initial p)
    (hK : 1 ≤ K p) :
    Real.log (GJ p i / GD p i) - (p.N : ℝ) * (wellU p - wellF p) =
      Real.log ((Real.exp ((p.N : ℝ) * wellF p) * WJ p) /
        (Real.exp ((p.N : ℝ) * wellU p) * WD p)) +
      Real.log (RJ p i / RD p i) +
      Real.log (GJ p i / (WJ p * RJ p i)) -
      Real.log (GD p i / (WD p * RD p i)) := by
  have hj := (GJ_pos p i hK).ne'
  have hd := (GD_pos p i hK).ne'
  have hwj := (WJ_pos p).ne'
  have hwd := (WD_pos p).ne'
  have hrj := (RJ_pos p i hK).ne'
  have hrd := (RD_pos p i hK).ne'
  rw [Real.log_div hj hd,
    Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hwj)
      (mul_ne_zero (Real.exp_ne_zero _) hwd),
    Real.log_mul (Real.exp_ne_zero _) hwj,
    Real.log_mul (Real.exp_ne_zero _) hwd,
    Real.log_exp, Real.log_exp,
    Real.log_div hrj hrd,
    Real.log_div hj (mul_ne_zero hwj hrj),
    Real.log_div hd (mul_ne_zero hwd hrd),
    Real.log_mul hwj hrj, Real.log_mul hwd hrd]
  ring


/- UNCOMPILED PREPARATION ONLY. Root is sole compiler; no production edits.
   Complete first frontier: actual OUTER resistance tail, with exact midpoint
   grid shift, strict separator, literal Nat.Ico indices and factor 1/N.
   No old DIRECT/discrete comparison is consumed. Remaining ordered-deficit
   assembly is specified precisely after the theorem, not asserted proved. -/

open CurieWeiss.Physical

private theorem actual_jump_outer_resistance_tail :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        (∑ k∈(Finset.Ico i.val.val (b p)).filter
          (fun k=>CurieWeiss.edgeMidpoint p.N k< -s p/2),
          (Cnormal p/h p)*CurieWeiss.edgeResistance p.N k (beta p))/(p.N:ℝ) ≤
            C*w p*Real.exp (-c*K p) := by
  classical
  obtain ⟨Ce,Ke,hCe,hKe,hedge⟩ := symmetric_midpoint_stirling_matching
  obtain ⟨M,hM,hgrid⟩ := gaussian_shifted_grid_sum (1/24:ℝ) (by norm_num)
  let B : ℝ := (1+Ce)*Real.cosh 1*Real.exp 1
  refine ⟨B*M,1/96,Ke,by dsimp only [B]; positivity,by norm_num,hKe,?_⟩
  intro p i hp
  have hK : 1≤K p := hKe.trans hp
  let n : ℝ := p.N
  let I := (Finset.Ico i.val.val (b p)).filter
    (fun k=>CurieWeiss.edgeMidpoint p.N k< -s p/2)
  let q : ℕ→ℝ := fun k=>(Cnormal p/h p)*CurieWeiss.edgeResistance p.N k (beta p)
  let G : ℕ→ℝ := fun k=>Real.exp (-(1/24:ℝ)*CurieWeiss.edgeMidpoint p.N k^2/w p^2)
  let E := Real.exp (-K p/96)
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (p.N:ℝ)
    exact_mod_cast p.N_pos
  have hh := h_pos p
  have hw := w_pos p
  have hs := s_mem_Ioo p
  have hβ0 : 0≤beta p := by dsimp only [beta]; linarith only [p.delta_pos]
  have hβ2 : beta p≤2 := by dsimp only [beta]; linarith only [p.delta_le]
  have hsδ : p.delta≤s p^2 := by
    have h := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs
      (well_characterization p.delta p.delta_pos p.delta_le).1.2
    linarith only [h,p.delta_pos]
  have hw2 : w p^2=1/(n*p.delta) := by
    dsimp only [w]
    rw [one_div_pow,Real.sq_sqrt (mul_pos hn p.delta_pos).le]
  have hwinv : 1/(w p^2)=n*p.delta := by rw [hw2,one_div_one_div]
  have hpoint (k : ℕ) (hk : k∈I) : q k/n≤B*h p*E*G k := by
    obtain ⟨hkI,hcut⟩ := Finset.mem_filter.mp hk
    obtain ⟨hklo,hkhi⟩ := Finset.mem_Ico.mp hkI
    obtain ⟨hkN,hu,hv⟩ := source_resistance_edge_endpoints_central p i hK k hkI
    let e : Edge p := ⟨k,hkN⟩
    let y := CurieWeiss.edgeMidpoint p.N k
    let g := Real.cosh (beta p*y)*Real.exp (n*CurieWeiss.entropyPotential (beta p) y)
    have hg : 0<g := mul_pos (Real.cosh_pos _) (Real.exp_pos _)
    have hratio : |q k/(n*h p*g)-1|≤Ce/n := by
      simpa only [q,rho,g,y,e,n,mul_assoc] using hedge p e hp hu hv
    have hCn : Ce/n≤Ce := by
      apply (div_le_iff₀ hn).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn1 hCe.le
    have hquot : q k/(n*h p*g)≤1+Ce := by
      have h := (abs_le.mp hratio).2
      linarith only [h,hCn]
    have hq : q k/n≤(1+Ce)*h p*g := by
      have heq : q k/n=(h p*g)*(q k/(n*h p*g)) := by
        field_simp [hn.ne',hh.ne',hg.ne']
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hquot (mul_pos hh hg).le).trans_eq (by ring)
    have hymid := segment_midpoint_bounds p i k hklo hkhi
    have hyneg : y<0 := hymid.2
    have hyhalf : |y|≤1/2 := by
      apply abs_le.mpr
      constructor
      · have hsquarter := s_lt_quarter p
        linarith only [hymid.1,hsquarter]
      · linarith only [hyneg]
    have harg : |beta p*y|≤1 := by
      rw [abs_mul,abs_of_nonneg hβ0]
      have h := mul_le_mul hβ2 hyhalf (abs_nonneg y) (by norm_num : (0:ℝ)≤2)
      norm_num at h
      exact h
    have hH : Real.cosh (beta p*y)≤Real.cosh 1 := by
      apply Real.cosh_le_cosh.2
      simpa only [abs_one] using harg
    have hstart : position p i.val≤y := by
      have hm := CurieWeiss.magnetization_monotone p.N p.N_pos hklo
      have hi : 0≤1/n := (one_div_pos.mpr hn).le
      change CurieWeiss.magnetization p.N i.val.val≤CurieWeiss.magnetization p.N k+1/n
      linarith only [hm,hi]
    have hent := entropy_rounded_saddle_envelope p hK i y hstart hyneg.le
    have hgGauss : g≤(Real.cosh 1*Real.exp 1)*Real.exp (-(1/12:ℝ)*y^2/w p^2) := by
      exact (mul_le_mul hH hent (Real.exp_pos _).le (Real.cosh_pos _).le).trans_eq (by ring)
    have hsy : s p/2≤|y| := by
      rw [abs_of_neg hyneg]
      linarith only [hcut]
    have hy2 : p.delta/4≤y^2 := by
      have h := pow_le_pow_left₀ (div_nonneg hs.1.le (by norm_num)) hsy 2
      rw [sq_abs] at h
      nlinarith only [h,hsδ]
    have hcost : K p/4≤y^2/w p^2 := by
      have h := mul_le_mul_of_nonneg_left hy2 (mul_nonneg hn.le p.delta_pos.le)
      change (n*p.delta^2)/4≤_
      have heq : y^2/w p^2=(n*p.delta)*y^2 := by
        rw [hw2]
        field_simp [hn.ne',p.delta_pos.ne']
      rw [heq]
      nlinarith only [h]
    have hsplit : Real.exp (-(1/12:ℝ)*y^2/w p^2)≤E*G k := by
      change Real.exp (-(1/12:ℝ)*y^2/w p^2)≤
        Real.exp (-K p/96)*Real.exp (-(1/24:ℝ)*y^2/w p^2)
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -(1/12:ℝ)*y^2/w p^2 = -(1/12:ℝ)*(y^2/w p^2) := by ring
      have h2 : -(1/24:ℝ)*y^2/w p^2 = -(1/24:ℝ)*(y^2/w p^2) := by ring
      rw [h1,h2]
      linarith only [hcost]
    calc
      _ ≤ (1+Ce)*h p*g := hq
      _ ≤ (1+Ce)*h p*((Real.cosh 1*Real.exp 1)*
          Real.exp (-(1/12:ℝ)*y^2/w p^2)) :=
        mul_le_mul_of_nonneg_left hgGauss (by positivity)
      _ ≤ (1+Ce)*h p*((Real.cosh 1*Real.exp 1)*(E*G k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsplit (by positivity)) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hgridp := hgrid 0 (-1+1/n) (h p) (w p) hh hw
    (h_div_w_le_one p hK) (b p)
  have hx (k : ℕ) : (-1+1/n)+h p*(k:ℝ)-0=CurieWeiss.edgeMidpoint p.N k := by
    dsimp only [h,CurieWeiss.edgeMidpoint,CurieWeiss.magnetization]
    ring
  simp_rw [hx] at hgridp
  change h p*(∑ k∈Finset.range (b p),G k)≤M*w p at hgridp
  have hsub : I⊆Finset.range (b p) := by
    intro k hk
    have hkb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_range.mpr hkb
  have hsumsub : (∑ k∈I,G k)≤∑ k∈Finset.range (b p),G k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _=>(Real.exp_pos _).le)
  have hgauss : h p*(∑ k∈I,G k)≤M*w p :=
    (mul_le_mul_of_nonneg_left hsumsub hh.le).trans hgridp
  change (∑ k∈I,q k)/n≤(B*M)*w p*Real.exp (-(1/96:ℝ)*K p)
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ k∈I,B*h p*E*G k := Finset.sum_le_sum hpoint
    _ = (B*E)*(h p*(∑ k∈I,G k)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ (B*E)*(M*w p) := mul_le_mul_of_nonneg_left hgauss (by dsimp only [B,E]; positivity)
    _ = _ := by dsimp only [E]; ring

/- PRECISE REMAINING ORDERED-DEFICIT ASSEMBLY (not asserted proved here):

1. Obtain Ca,ca,Ka from actual_jump_outer_resistance_tail and Ct,ct,Kt from
   actual_discrete_centered_well_tail, all before p and i.
2. Right-mass filter {j<b | -s/2 < x_j} is a subset of the strict outside /4
   tail: s≥sqrt(delta) gives x_j+s>s/2≥sqrt(delta)/2>sqrt(delta)/4.
   Sum monotonicity uses genuine nonnegative raw omega on range b.
3. Produce lower bounds (not new premises): Z*WJ ≥ cW*w/2 from central
   well matching + reference lower bound + nonnegative outside tail; and
   RJ/N ≥ cR*w/2 from actual_jump_resistance_marginal + reference lower.
   Increase K0 to dominate 2*Cmarginal/cW and 2*Cresistance/cR, using K≤N.
   All constants, including these positive lower-bound witnesses, precede p,i.
4. Apply actual_jump_ordered_deficit_split p i (-s/2). Its first term divided
   by WJ*RJ is bounded by outerRJleft/RJ ≤ (2*Ca/cR)*exp(-ca*K), with N
   canceled via both outer tail and RJ/N. The second term is rightMass/WJ
   ≤ (2*Ct/cW)*exp(-ct*K), with Z canceled via both centered mass bounds.
5. With c=min ca ct and a larger uniform C, conclude
   0 ≤ WJ*RJ-GJ ≤ C*exp(-c*K)*(WJ*RJ), as well as positivity WJ,RJ.
   This uses the actual discrete ordered Green quantity, all ties, strict
   midpoint separator, and the original clock normalization. No tail bound
   or marginal lower bound may be promoted to an extra root hypothesis.
 -/

-- NEW UNCOMPILED preparation, 2026-12-15. Root sole compiler.
-- Exact actual-density bookkeeping for source cw-order; no quantitative tail,
-- pointwise M/W estimate, old DIRECT central comparison, or Tonelli assumption.
-- Uses only genuine GreenPositivity continuity and exact speed/scale gauge.

private theorem actual_diffusion_ordered_deficit
    (p:CurieWeiss.Physical.Parameters) (i:CurieWeiss.Physical.Initial p)
    (hK:1≤CurieWeiss.Physical.K p) :
    let t:ℝ:= -CurieWeiss.Physical.s p/2
    let w:ℝ→ℝ:=fun x=>(CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x)⁻¹ *
      Real.exp (-((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x))
    let r:ℝ→ℝ:=fun x=>(p.N:ℝ)*
      Real.exp ((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x)
    0≤CurieWeiss.Physical.WD p*CurieWeiss.Physical.RD p i-CurieWeiss.Physical.GD p i ∧
    CurieWeiss.Physical.WD p*CurieWeiss.Physical.RD p i-CurieWeiss.Physical.GD p i≤
      CurieWeiss.Physical.WD p*(∫ y in CurieWeiss.Physical.position p i.val..t,r y)+
      CurieWeiss.Physical.RD p i*(∫ x in t..0,w x) := by
  let a:ℝ:=CurieWeiss.Physical.position p i.val
  let t:ℝ:= -CurieWeiss.Physical.s p/2
  let w:ℝ→ℝ:=CurieWeiss.Physical.diffusionInnerMassDensity p
  let r:ℝ→ℝ:=fun x=>(p.N:ℝ)*CurieWeiss.Physical.diffusionScaleDensity p x
  let M:ℝ→ℝ:=CurieWeiss.Physical.diffusionInnerMassPrimitive p
  let W:ℝ:=CurieWeiss.Physical.WD p
  let R:ℝ:=CurieWeiss.Physical.RD p i
  let B:ℝ→ℝ:=fun y=>W-M y
  let H:ℝ→ℝ:=fun y=>r y*B y
  change 0≤W*R-CurieWeiss.Physical.GD p i ∧
    W*R-CurieWeiss.Physical.GD p i≤W*(∫ y in a..t,r y)+R*(∫ x in t..0,w x)
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hs:=CurieWeiss.Physical.s_mem_Ioo p
  have ha: a∈Icc (-1:ℝ) 1:=CurieWeiss.Physical.position_bounds p i.val
  have ht:t∈Icc (-1:ℝ) 1:=by
    dsimp only [t]
    constructor <;>linarith only [hs.1,hs.2]
  have ht0:t≤0:=by dsimp only [t];linarith only [hs.1]
  have hgeom:=CurieWeiss.Physical.localization_root_rounding_bounds p hK
  have hround:=(abs_le.mp (CurieWeiss.Physical.initial_rounding p i)).2
  have hat:a≤t:=by
    change CurieWeiss.Physical.position p i.val ≤ -CurieWeiss.Physical.s p/2
    calc
      _ ≤ -CurieWeiss.Physical.s p+1/(p.N:ℝ) := by linarith only [hround]
      _ ≤ -CurieWeiss.Physical.s p+Real.sqrt p.delta/4 := add_le_add le_rfl hgeom.2.2
      _ ≤ _ := by linarith only [hgeom.1,hs.1]
  have ha0:a≤0:=hat.trans ht0
  have hz:(0:ℝ)∈Icc (-1:ℝ) 1:=by norm_num
  have hl:(-1:ℝ)∈Icc (-1:ℝ) 1:=by norm_num
  have hwcont:ContinuousOn w (Icc (-1:ℝ) 1):=
    CurieWeiss.Physical.diffusionInnerMassDensity_continuousOn p
  have hrcont:ContinuousOn r (Icc (-1:ℝ) 1):=
    continuousOn_const.mul (CurieWeiss.Physical.diffusionScaleDensity_continuousOn p)
  have hMcont:ContinuousOn M (Icc (-1:ℝ) 1):=
    CurieWeiss.Physical.diffusionInnerMassPrimitive_continuousOn p
  have hHcont:ContinuousOn H (Icc (-1:ℝ) 1):=
    hrcont.mul (continuousOn_const.sub hMcont)
  have hiw(u v:ℝ)(hu:u∈Icc (-1:ℝ) 1)(hv:v∈Icc (-1:ℝ) 1):
      IntervalIntegrable w volume u v:=
    (hwcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hir(u v:ℝ)(hu:u∈Icc (-1:ℝ) 1)(hv:v∈Icc (-1:ℝ) 1):
      IntervalIntegrable r volume u v:=
    (hrcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hiH(u v:ℝ)(hu:u∈Icc (-1:ℝ) 1)(hv:v∈Icc (-1:ℝ) 1):
      IntervalIntegrable H volume u v:=
    (hHcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hwnon(x:ℝ)(hx:x∈Icc (-1:ℝ) 1):0≤w x:=
    (CurieWeiss.Physical.diffusionInnerMassDensity_pos p hx).le
  have hrnon(x:ℝ):0≤r x:=by
    dsimp only [r,CurieWeiss.Physical.diffusionScaleDensity]
    positivity
  have hW:W=∫ x in (-1:ℝ)..0,w x:=by
    change (∫ x in (-1:ℝ)..0,CurieWeiss.Physical.diffusionAdjustedInnerMassDensity p x)=_
    apply intervalIntegral.integral_congr
    intro x hx
    exact (CurieWeiss.speed_density_gauge p.N (CurieWeiss.Physical.beta p)
      (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p))
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p)) x p.N_pos).symm
  have hR:R=∫ x in a..0,r x:=by
    change (p.N:ℝ)*(∫ x in a..0,CurieWeiss.Physical.diffusionAdjustedScaleDensity p x)=_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    exact (CurieWeiss.scale_density_gauge p.N (CurieWeiss.Physical.beta p)
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p)) x p.N_pos).symm
  have hGD:CurieWeiss.Physical.GD p i=∫ y in a..0,r y*M y:=by
    calc
      _ = (p.N:ℝ)*(∫ y in a..0,CurieWeiss.Physical.diffusionScaleDensity p y*M y):=rfl
      _ = ∫ y in a..0,(p.N:ℝ)*(CurieWeiss.Physical.diffusionScaleDensity p y*M y):=
        (intervalIntegral.integral_const_mul _ _).symm
      _ = _:=by
        apply intervalIntegral.integral_congr
        intro y hy
        dsimp only [r]
        ring
  have hB(y:ℝ)(hy:y∈Icc (-1:ℝ) 0):B y=∫ x in y..0,w x:=by
    have hyp:y∈Icc (-1:ℝ) 1:=⟨hy.1,hy.2.trans (by norm_num)⟩
    have hsplit:=intervalIntegral.integral_add_adjacent_intervals (hiw (-1) y hl hyp) (hiw y 0 hyp hz)
    change (∫ x in (-1:ℝ)..y,w x)+(∫ x in y..0,w x)=(∫ x in (-1:ℝ)..0,w x) at hsplit
    rw [←hW] at hsplit
    change W-(∫ x in (-1:ℝ)..y,w x)=_
    linarith only [hsplit]
  have hBnon(y:ℝ)(hy:y∈Icc (-1:ℝ) 0):0≤B y:=by
    rw [hB y hy]
    apply intervalIntegral.integral_nonneg hy.2
    intro x hx
    exact hwnon x ⟨hy.1.trans hx.1,hx.2.trans (by norm_num)⟩
  have hBleW(y:ℝ)(hy:y∈Icc (-1:ℝ) 0):B y≤W:=by
    have hmn:=CurieWeiss.Physical.diffusionInnerMassPrimitive_nonneg p
      ⟨hy.1,hy.2.trans (by norm_num)⟩
    change W-M y≤W
    linarith only [hmn]
  have hBt:t∈Icc (-1:ℝ) 0:=⟨ht.1,ht0⟩
  have hBright(y:ℝ)(hy:y∈Icc t 0):B y≤B t:=by
    have hyp:y∈Icc (-1:ℝ) 1:=⟨ht.1.trans hy.1,hy.2.trans (by norm_num)⟩
    have hsplit:=intervalIntegral.integral_add_adjacent_intervals (hiw t y ht hyp) (hiw y 0 hyp hz)
    rw [←hB t hBt,←hB y ⟨hyp.1,hy.2⟩] at hsplit
    have hnon:0≤∫ x in t..y,w x:=by
      apply intervalIntegral.integral_nonneg hy.1
      intro x hx
      exact hwnon x ⟨ht.1.trans hx.1,(hx.2.trans hy.2).trans (by norm_num)⟩
    linarith only [hsplit,hnon]
  have hidentity:W*R-CurieWeiss.Physical.GD p i=∫ y in a..0,H y:=by
    have hiRM:IntervalIntegrable (fun y=>r y*M y) volume a 0:=
      ((hrcont.mul hMcont).mono (uIcc_subset_Icc ha hz)).intervalIntegrable
    calc
      _ = W*(∫ y in a..0,r y)-(∫ y in a..0,r y*M y):=by rw [hR,hGD]
      _ = (∫ y in a..0,W*r y)-(∫ y in a..0,r y*M y):=by
        conv_rhs => rw [intervalIntegral.integral_const_mul]
      _ = ∫ y in a..0,W*r y-r y*M y:=
        (intervalIntegral.integral_sub ((hir a 0 ha hz).const_mul W) hiRM).symm
      _ = _:=by
        apply intervalIntegral.integral_congr
        intro y hy
        dsimp only [H,B]
        ring
  have hnon:0≤W*R-CurieWeiss.Physical.GD p i:=by
    rw [hidentity]
    apply intervalIntegral.integral_nonneg ha0
    intro y hy
    exact mul_nonneg (hrnon y) (hBnon y ⟨ha.1.trans hy.1,hy.2⟩)
  have hleft:(∫ y in a..t,H y)≤W*(∫ y in a..t,r y):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hat (hiH a t ha ht) ((hir a t ha ht).const_mul W)
    intro y hy
    have hb:=hBleW y ⟨ha.1.trans hy.1,hy.2.trans ht0⟩
    have hm:=mul_le_mul_of_nonneg_left hb (hrnon y)
    change r y*B y≤W*r y
    nlinarith only [hm]
  have hrpartial:(∫ y in t..0,r y)≤R:=by
    have hsplit:=intervalIntegral.integral_add_adjacent_intervals (hir a t ha ht) (hir t 0 ht hz)
    rw [←hR] at hsplit
    have hnon:0≤∫ y in a..t,r y:=intervalIntegral.integral_nonneg hat (fun y hy=>hrnon y)
    linarith only [hsplit,hnon]
  have hright:(∫ y in t..0,H y)≤R*B t:=by
    have hbound:(∫ y in t..0,H y)≤B t*(∫ y in t..0,r y):=by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on ht0 (hiH t 0 ht hz) ((hir t 0 ht hz).const_mul (B t))
      intro y hy
      have hm:=mul_le_mul_of_nonneg_left (hBright y hy) (hrnon y)
      change r y*B y≤B t*r y
      nlinarith only [hm]
    have hm:=mul_le_mul_of_nonneg_left hrpartial (hBnon t hBt)
    nlinarith only [hbound,hm]
  refine ⟨hnon,?_⟩
  have hsplit:=intervalIntegral.integral_add_adjacent_intervals (hiH a t ha ht) (hiH t 0 ht hz)
  rw [←hB t hBt]
  rw [hidentity]
  nlinarith only [hsplit,hleft,hright]

-- All ordered integrals are on actual closed physical endpoint ranges; interval
-- integrals use Ioc internally, so separator atoms/closed endpoints are null.
-- K≥1 suffices for a≤t≤0 via canonical rounding/root geometry, for every tied i.
-- The exact missing mass is B(y)=W−M(y)=integral_y^0 w, not an assumed ratio.
-- Quantitative estimates for the two displayed tails remain separate tasks.

private theorem physical_error_epsilon_threshold (c ε : ℝ) (hc : 0<c) (hε : 0<ε) :
    ∃ K0 : ℝ, 1≤K0 ∧ ∀ p : Parameters, K0≤K p →
      1/(p.N:ℝ)+Real.exp (-c*K p)≤ε := by
  refine ⟨max 1 (max (2/ε) (2/(c*ε))),le_max_left _ _,?_⟩
  intro p hp
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hK1 : 1≤K p := (le_max_left _ _).trans hp
  have hK0 : 0<K p := lt_of_lt_of_le zero_lt_one hK1
  have hd1 : p.delta≤1 := p.delta_le.trans (by norm_num)
  have hd2 : p.delta^2≤1 := by
    nlinarith [mul_nonneg p.delta_pos.le (sub_nonneg.mpr hd1)]
  have hKN : K p≤(p.N:ℝ) := by
    exact (mul_le_mul_of_nonneg_left hd2 hn.le).trans_eq (mul_one _)
  have hKε : 2/ε≤K p :=
    ((le_max_left (2/ε) (2/(c*ε))).trans (le_max_right 1 _)).trans hp
  have hKcε : 2/(c*ε)≤K p :=
    ((le_max_right (2/ε) (2/(c*ε))).trans (le_max_right 1 _)).trans hp
  have hNsmall : 1/(p.N:ℝ)≤ε/2 := by
    have h := (div_le_iff₀ hε).mp hKε
    have hh := mul_le_mul_of_nonneg_right hKN hε.le
    apply (div_le_iff₀ hn).2
    nlinarith only [h,hh]
  have hcK : 0<c*K p := mul_pos hc hK0
  have hE : c*K p≤Real.exp (c*K p) := by
    have h := Real.add_one_le_exp (c*K p)
    linarith only [h]
  have hExpInv : Real.exp (-c*K p)≤1/(c*K p) := by
    rw [show -c*K p=-(c*K p) by ring,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le hcK hE
  have hInvSmall : 1/(c*K p)≤ε/2 := by
    have h := (div_le_iff₀ (mul_pos hc hε)).mp hKcε
    apply (div_le_iff₀ hcK).2
    nlinarith only [h]
  exact (add_le_add hNsmall (hExpInv.trans hInvSmall)).trans_eq (by ring)

private theorem actual_four_normalized_marginals_lower :
    ∃ c K0 : ℝ, 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        c*w p≤Real.exp ((p.N:ℝ)*wellF p)*WJ p ∧
        c*w p≤Real.exp ((p.N:ℝ)*wellU p)*WD p ∧
        c*w p≤RJ p i/(p.N:ℝ) ∧ c*w p≤RD p i/(p.N:ℝ) := by
  obtain ⟨Cj,cj,Kj,hCj,hcj,hKj,hWJ⟩ := actual_discrete_centered_well_mass_matching
  obtain ⟨Cd,cd,Kd,hCd,hcd,hKd,hWD⟩ := actual_diffusion_well_mass_comparison
  obtain ⟨Cr,Kr,hCr,hKr,hRJ⟩ := actual_jump_resistance_marginal
  obtain ⟨Cs,Ks,hCs,hKs,hRD⟩ := actual_diffusion_resistance_comparison
  obtain ⟨a,Ka,ha,hKa,href⟩ := actual_reference_pair_integral_lower
  let C := Cj+Cd+Cr+Cs
  let c := min cj cd
  let ε := a/(2*C)
  have hC : 0<C := by dsimp only [C]; positivity
  have hc : 0<c := lt_min hcj hcd
  have hε : 0<ε := by dsimp only [ε]; positivity
  obtain ⟨Ke,hKe,hepsilon⟩ := physical_error_epsilon_threshold c ε hc hε
  let Kbase := max Ka (max Kj (max Kd (max Kr Ks)))
  refine ⟨a/2,max Ke Kbase,by positivity,hKe.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hKeP : Ke≤K p := (le_max_left Ke Kbase).trans hp
  have hbase : Kbase≤K p := (le_max_right Ke Kbase).trans hp
  have hKaP : Ka≤K p := (le_max_left Ka _).trans hbase
  have hrest1 : max Kj (max Kd (max Kr Ks))≤K p := (le_max_right Ka _).trans hbase
  have hKjP : Kj≤K p := (le_max_left Kj _).trans hrest1
  have hrest2 : max Kd (max Kr Ks)≤K p := (le_max_right Kj _).trans hrest1
  have hKdP : Kd≤K p := (le_max_left Kd _).trans hrest2
  have hrest3 : max Kr Ks≤K p := (le_max_right Kd _).trans hrest2
  have hKrP : Kr≤K p := (le_max_left Kr Ks).trans hrest3
  have hKsP : Ks≤K p := (le_max_right Kr Ks).trans hrest3
  have hKnon : 0≤K p := (by norm_num : (0:ℝ)≤1).trans (hKe.trans hKeP)
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hw : 0≤w p := (w_pos p).le
  let E := 1/(p.N:ℝ)+Real.exp (-c*K p)
  let IW := ∫ x in completeWellRegion p,(Real.sqrt (1-x^2))⁻¹*
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))
  let IR := ∫ x in position p i.val..0,Real.cosh (beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)
  have hEsmall : E≤ε := hepsilon p hKeP
  have hcoeff : C*E≤a/2 := by
    calc
      _ ≤ C*ε := mul_le_mul_of_nonneg_left hEsmall hC.le
      _ = a/2 := by dsimp only [ε]; field_simp [hC.ne']
  have hE0 : 0≤E := by dsimp only [E]; positivity
  have hNpart : 1/(p.N:ℝ)≤E := by
    dsimp only [E]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hjexp : Real.exp (-cj*K p)≤Real.exp (-c*K p) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left cj cd) hKnon
    dsimp only [c]
    nlinarith only [h]
  have hdexp : Real.exp (-cd*K p)≤Real.exp (-c*K p) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right cj cd) hKnon
    dsimp only [c]
    nlinarith only [h]
  have hCjC : Cj≤C := by dsimp only [C]; linarith only [hCd,hCr,hCs]
  have hCdC : Cd≤C := by dsimp only [C]; linarith only [hCj,hCr,hCs]
  have hCrC : Cr≤C := by dsimp only [C]; linarith only [hCj,hCd,hCs]
  have hCsC : Cs≤C := by dsimp only [C]; linarith only [hCj,hCd,hCr]
  have hrefs := href p i hKaP
  have hIW : a*w p≤IW := hrefs.1
  have hIR : a*w p≤IR := hrefs.2
  -- Conditional scalar arithmetic is applied only to the four actual estimates below.
  have htransfer (m ref A er : ℝ)
      (hA0 : 0≤A) (hAC : A≤C) (her0 : 0≤er) (herE : er≤E)
      (hrefactual : a*w p≤ref) (herractual : |m-ref|≤A*w p*er) :
      a/2*w p≤m := by
    have hcommon : |m-ref|≤C*w p*E := herractual.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hAC hw) herE her0 (mul_nonneg hC.le hw))
    have hsmall : C*w p*E≤a/2*w p := by
      calc
        _ = (C*E)*w p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hw
    have h := (abs_le.mp (hcommon.trans hsmall)).1
    nlinarith only [h,hrefactual]
  have hRJerr : |RJ p i/(p.N:ℝ)-IR|≤Cr*w p*(1/(p.N:ℝ)) :=
    (hRJ p i hKrP).trans_eq (by ring)
  have hRDerr : |RD p i/(p.N:ℝ)-IR|≤Cs*w p*(1/(p.N:ℝ)) :=
    (hRD p i hKsP).trans_eq (by ring)
  refine ⟨?_,?_,?_,?_⟩
  · exact htransfer _ IW Cj (1/(p.N:ℝ)+Real.exp (-cj*K p))
      hCj.le hCjC (by positivity) (add_le_add le_rfl hjexp) hIW (hWJ p hKjP)
  · exact htransfer _ IW Cd (1/(p.N:ℝ)+Real.exp (-cd*K p))
      hCd.le hCdC (by positivity) (add_le_add le_rfl hdexp) hIW (hWD p hKdP)
  · exact htransfer _ IR Cr (1/(p.N:ℝ)) hCr.le hCrC (one_div_pos.mpr hn).le hNpart hIR hRJerr
  · exact htransfer _ IR Cs (1/(p.N:ℝ)) hCs.le hCsC (one_div_pos.mpr hn).le hNpart hIR hRDerr

private theorem actual_diffusion_separator_tails :
    ∃ C c K0:ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    ∀ (p:CurieWeiss.Physical.Parameters) (i:CurieWeiss.Physical.Initial p),
      K0≤CurieWeiss.Physical.K p →
      let t:ℝ:= -CurieWeiss.Physical.s p/2
      let w:ℝ→ℝ:=fun x=>(CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x)⁻¹ *
        Real.exp (-((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x))
      let r:ℝ→ℝ:=fun x=>(p.N:ℝ)*
        Real.exp ((p.N:ℝ)*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x)
      Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellU p)*(∫ x in t..0,w x)≤
        C*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p) ∧
      (∫ x in CurieWeiss.Physical.position p i.val..t,r x)/(p.N:ℝ)≤
        C*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p) := by
  obtain ⟨ct,Ct,Kt,hct,hCt,hKt,htail⟩:=CurieWeiss.Physical.diffusion_centered_well_tail
  obtain ⟨cu,hcu,Cu,hCu,Ku,hKu,hphase⟩:=CurieWeiss.Physical.uniform_phase_localization
  obtain ⟨M,hM,hmom⟩:=CurieWeiss.Physical.gaussian_moments_upto_four (cu/2) (by positivity)
  let D:ℝ:=Real.cosh 1*Cu
  have hD:0<D:=mul_pos (Real.cosh_pos _) hCu
  let c:ℝ:=min ct (cu/8)
  have hc:0<c:=lt_min hct (by positivity)
  refine ⟨Ct+D*M,c,max Kt Ku,by positivity,hc,hKt.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hpt:Kt≤CurieWeiss.Physical.K p:=(le_max_left _ _).trans hp
  have hpu:Ku≤CurieWeiss.Physical.K p:=(le_max_right _ _).trans hp
  have hK:1≤CurieWeiss.Physical.K p:=hKt.trans hpt
  have hn:0<(p.N:ℝ):=Nat.cast_pos.mpr p.N_pos
  have hw:=CurieWeiss.Physical.w_pos p
  let a:ℝ:=CurieWeiss.Physical.position p i.val
  let t:ℝ:= -CurieWeiss.Physical.s p/2
  let w:ℝ→ℝ:=CurieWeiss.Physical.diffusionInnerMassDensity p
  let r:ℝ→ℝ:=fun x=>(p.N:ℝ)*CurieWeiss.Physical.diffusionScaleDensity p x
  let U:ℝ→ℝ:=CurieWeiss.adjustedPotential p.N (CurieWeiss.Physical.beta p)
    (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p))
  let v:ℝ→ℝ:=fun x=>(CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x*
    Real.cosh (CurieWeiss.Physical.beta p*x))⁻¹*Real.exp (-((p.N:ℝ)*U x))
  let e:ℝ:=Real.exp ((p.N:ℝ)*CurieWeiss.Physical.wellU p)
  let T:Set ℝ:=Icc (-1:ℝ) 0∩{x:ℝ|Real.sqrt p.delta/8≤|x+CurieWeiss.Physical.s p|}
  let J:Set ℝ:=Icc t 0
  let E:ℝ:=Real.exp (-(cu/8)*CurieWeiss.Physical.K p)
  let G:ℝ→ℝ:=fun x=>Real.exp (-(cu/2)*x^2/CurieWeiss.Physical.w p^2)
  have hs:=CurieWeiss.Physical.s_mem_Ioo p
  have hgeom:=CurieWeiss.Physical.localization_root_rounding_bounds p hK
  have ht:t∈Icc (-1:ℝ) 0:=by dsimp only [t];constructor <;>linarith only [hs.1,hs.2]
  have hround:=(abs_le.mp (CurieWeiss.Physical.initial_rounding p i)).2
  have hat:a≤t:=by
    calc
      a ≤ -CurieWeiss.Physical.s p+1/(p.N:ℝ) := by dsimp only [a]; linarith only [hround]
      _ ≤ -CurieWeiss.Physical.s p+Real.sqrt p.delta/4 := add_le_add le_rfl hgeom.2.2
      _ ≤ t := by dsimp only [t]; linarith only [hgeom.1,Real.sqrt_nonneg p.delta]
  have ha: a∈Icc (-1:ℝ) 1:=CurieWeiss.Physical.position_bounds p i.val
  have hT:MeasurableSet T ∧ IntegrableOn v T ∧
      e*(∫ x in T,v x)≤Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p):=
    htail p hpt
  have hwv:w=v:=by
    funext x
    exact CurieWeiss.speed_density_gauge p.N (CurieWeiss.Physical.beta p)
      (CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p))
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p)) x p.N_pos
  have hJT:J⊆T:=by
    intro x hx
    refine ⟨⟨ht.1.trans hx.1,hx.2⟩,?_⟩
    have hr:=Real.sqrt_nonneg p.delta
    have hlow:Real.sqrt p.delta/8≤x+CurieWeiss.Physical.s p:=by
      dsimp only [J,t] at hx
      linarith only [hx.1,hgeom.1,hr]
    exact hlow.trans (le_abs_self _)
  have hvnon:0≤ᵐ[volume.restrict T] v:=by
    filter_upwards [ae_restrict_mem hT.1] with x hx
    have hphys:x∈Icc (-1:ℝ) 1:=⟨hx.1.1,hx.1.2.trans (by norm_num)⟩
    have hpos:=CurieWeiss.Physical.diffusionInnerMassDensity_pos p hphys
    change 0≤v x
    rw [←hwv]
    exact hpos.le
  have hmono:(∫ x in J,v x)≤∫ x in T,v x:=
    setIntegral_mono_set hT.2.1 hvnon (Filter.Eventually.of_forall (fun x hx=>hJT hx))
  have hinner:e*(∫ x in t..0,w x)≤
      Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p):=by
    have hconvert:(∫ x in t..0,w x)=∫ x in J,v x:=by
      rw [hwv,intervalIntegral.integral_of_le ht.2]
      exact integral_Icc_eq_integral_Ioc.symm
    rw [hconvert]
    exact (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hT.2.2
  obtain ⟨hGint,hGbound⟩:=hmom 0 (CurieWeiss.Physical.w p) hw 0 (by norm_num)
  simp only [sub_zero,pow_zero,one_mul,Nat.zero_add,pow_one] at hGint hGbound
  change Integrable G at hGint
  change (∫ x:ℝ,G x)≤M*CurieWeiss.Physical.w p at hGbound
  have hnd:0<(p.N:ℝ)*p.delta:=mul_pos hn p.delta_pos
  have hw2:CurieWeiss.Physical.w p^2=1/((p.N:ℝ)*p.delta):=by
    unfold CurieWeiss.Physical.w
    rw [one_div_pow,Real.sq_sqrt hnd.le]
  have hwi:1/CurieWeiss.Physical.w p^2=(p.N:ℝ)*p.delta:=by rw [hw2,one_div_one_div]
  have hr:=Real.sqrt_nonneg p.delta
  have hr2:=Real.sq_sqrt p.delta_pos.le
  have hrsmall:Real.sqrt p.delta≤1/10:=by nlinarith only [hr,hr2,p.delta_le]
  have hia:|a|≤2*Real.sqrt p.delta:=
    (CurieWeiss.Physical.initial_position_sqrt_bounds p hK i).1
  have hβ0:0≤CurieWeiss.Physical.beta p:=by unfold CurieWeiss.Physical.beta;linarith only [p.delta_pos]
  have hβ2:CurieWeiss.Physical.beta p≤2:=by unfold CurieWeiss.Physical.beta;linarith only [p.delta_le]
  have houterpoint(x:ℝ)(hx:x∈Icc a t):
      CurieWeiss.Physical.diffusionScaleDensity p x≤(D*E)*G x:=by
    have hx0:x≤0:=hx.2.trans ht.2
    have hxc:|x|≤2*Real.sqrt p.delta:=by
      apply abs_le.mpr
      exact ⟨(abs_le.mp hia).1.trans hx.1,hx0.trans (by positivity)⟩
    have hxhalf:|x|≤1/2:=by linarith only [hxc,hrsmall]
    have hH:Real.cosh (CurieWeiss.Physical.beta p*x)≤Real.cosh 1:=by
      apply Real.cosh_le_cosh.2
      rw [abs_mul,abs_of_nonneg hβ0,abs_one]
      have hm:=mul_le_mul hβ2 hxhalf (abs_nonneg x) (by norm_num:(0:ℝ)≤2)
      norm_num at hm
      exact hm
    have hlocal:Real.exp ((p.N:ℝ)*U x)≤Cu*Real.exp (-cu*x^2/CurieWeiss.Physical.w p^2):=by
      have h:=(hphase p hpu).2 i x hx.1 hx0
      have hpos:=Real.exp_pos ((p.N:ℝ)*CurieWeiss.entropyPotential (1+p.delta) x)
      change Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (1+p.delta) x)+
        Real.exp ((p.N:ℝ)*U x)≤Cu*Real.exp (-cu*x^2/CurieWeiss.Physical.w p^2) at h
      linarith only [h,hpos]
    have hdist:p.delta≤4*x^2:=by
      have hxx:Real.sqrt p.delta/2≤ -x:=by
        dsimp only [t] at hx
        linarith only [hx.2,hgeom.1]
      have hp:=pow_le_pow_left₀ (div_nonneg hr (by norm_num:(0:ℝ)≤2)) hxx 2
      nlinarith only [hp,hr2]
    have hsplit:Real.exp (-cu*x^2/CurieWeiss.Physical.w p^2)≤E*G x:=by
      have hm:=mul_le_mul_of_nonneg_left hdist (mul_nonneg hcu.le hnd.le)
      have heq(q:ℝ):-q*x^2/CurieWeiss.Physical.w p^2=(-q*x^2)*((p.N:ℝ)*p.delta):=by
        calc
          _ = (-q*x^2)*(1/CurieWeiss.Physical.w p^2):=div_eq_mul_one_div _ _
          _ = _:=by rw [hwi]
      dsimp only [E,G]
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [heq cu,heq (cu/2)]
      unfold CurieWeiss.Physical.K
      nlinarith only [hm]
    have hgauge:=CurieWeiss.scale_density_gauge p.N (CurieWeiss.Physical.beta p)
      (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p)) x p.N_pos
    change CurieWeiss.Physical.diffusionScaleDensity p x=
      Real.cosh (CurieWeiss.Physical.beta p*x)*Real.exp ((p.N:ℝ)*U x) at hgauge
    rw [hgauge]
    calc
      _ ≤ Real.cosh 1*(Cu*Real.exp (-cu*x^2/CurieWeiss.Physical.w p^2)):=
        mul_le_mul hH hlocal (Real.exp_pos _).le (Real.cosh_pos _).le
      _ ≤ Real.cosh 1*(Cu*(E*G x)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hCu.le) (Real.cosh_pos _).le
      _ = _:=by dsimp only [D];ring
  have hwindow:Icc a t⊆Icc (-1:ℝ) 1:=by
    intro x hx
    exact ⟨ha.1.trans hx.1,hx.2.trans (ht.2.trans (by norm_num))⟩
  have hscaleInt:IntervalIntegrable (CurieWeiss.Physical.diffusionScaleDensity p) volume a t:=
    ((CurieWeiss.Physical.diffusionScaleDensity_continuousOn p).mono hwindow).intervalIntegrable_of_Icc hat
  have houter:(∫ x in a..t,r x)/(p.N:ℝ)≤D*M*CurieWeiss.Physical.w p*E:=by
    have hcancel:(∫ x in a..t,r x)/(p.N:ℝ)=
        ∫ x in a..t,CurieWeiss.Physical.diffusionScaleDensity p x:=by
      dsimp only [r]
      rw [intervalIntegral.integral_const_mul,mul_div_cancel_left₀ _ hn.ne']
    rw [hcancel]
    calc
      _ ≤ ∫ x in a..t,(D*E)*G x:=
        intervalIntegral.integral_mono_on hat hscaleInt ((hGint.const_mul (D*E)).intervalIntegrable) houterpoint
      _ = (D*E)*(∫ x in a..t,G x):=intervalIntegral.integral_const_mul _ _
      _ ≤ (D*E)*(∫ x:ℝ,G x):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [intervalIntegral.integral_of_le hat]
        exact setIntegral_le_integral hGint (Filter.Eventually.of_forall (fun x=>(Real.exp_pos _).le))
      _ ≤ (D*E)*(M*CurieWeiss.Physical.w p):=mul_le_mul_of_nonneg_left hGbound (by positivity)
      _ = _:=by ring
  have hEt:Real.exp (-ct*CurieWeiss.Physical.K p)≤Real.exp (-c*CurieWeiss.Physical.K p):=by
    apply Real.exp_le_exp.mpr
    have hm:=mul_le_mul_of_nonneg_right (min_le_left ct (cu/8)) (by linarith only [hK]:0≤CurieWeiss.Physical.K p)
    change -ct*CurieWeiss.Physical.K p≤ -c*CurieWeiss.Physical.K p
    nlinarith only [hm]
  have hEu:E≤Real.exp (-c*CurieWeiss.Physical.K p):=by
    apply Real.exp_le_exp.mpr
    have hm:=mul_le_mul_of_nonneg_right (min_le_right ct (cu/8)) (by linarith only [hK]:0≤CurieWeiss.Physical.K p)
    change -(cu/8)*CurieWeiss.Physical.K p≤ -c*CurieWeiss.Physical.K p
    nlinarith only [hm]
  change e*(∫ x in t..0,w x)≤(Ct+D*M)*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p) ∧
    (∫ x in a..t,r x)/(p.N:ℝ)≤(Ct+D*M)*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p)
  constructor
  · calc
      _ ≤ Ct*CurieWeiss.Physical.w p*Real.exp (-ct*CurieWeiss.Physical.K p):=hinner
      _ ≤ Ct*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p):=
        mul_le_mul_of_nonneg_left hEt (by positivity)
      _ ≤ _:=by
        have hh:0≤D*M*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p):=by positivity
        nlinarith only [hh]
  · calc
      _ ≤ D*M*CurieWeiss.Physical.w p*E:=houter
      _ ≤ D*M*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p):=
        mul_le_mul_of_nonneg_left hEu (by positivity)
      _ ≤ _:=by
        have hh:0≤Ct*CurieWeiss.Physical.w p*Real.exp (-c*CurieWeiss.Physical.K p):=by positivity
        nlinarith only [hh]

-- Endpoint audit: inner closed J and interval Ioc differ only at the null t;
-- outer intervals are exactly xi..t. No endpoint cell or tied initial is removed.
-- Constants C=Ct+cosh(1)*Cu*M, c=min(ct,cu/8), K0=max(Kt,Ku), all before p,i.
                                                                             

private theorem ordered_jump_relative_scalar
    (a w n Z W R G L T CL CT E : ℝ)
    (ha : 0<a) (hw : 0<w) (hn : 0<n) (hZ : 0<Z)
    (hCL : 0≤CL) (hCT : 0≤CT) (hE : 0≤E)
    (hWlower : a*w≤Z*W) (hRlower : a*w≤R/n)
    (hL : L/n≤CL*w*E) (hT : Z*T≤CT*w*E)
    (hdef0 : 0≤W*R-G) (hdef : W*R-G≤W*L+R*T) :
    0≤1-G/(W*R) ∧ 1-G/(W*R)≤((CL+CT)/a)*E := by
  have haw : 0<a*w := mul_pos ha hw
  have hW : 0<W := by
    by_contra h
    have hh := mul_nonpos_of_nonneg_of_nonpos hZ.le (le_of_not_gt h)
    linarith only [hh,haw,hWlower]
  have hR : 0<R := by
    by_contra h
    have hh := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hn.le
    linarith only [hh,haw,hRlower]
  have hWR : 0<W*R := mul_pos hW hR
  have hLc : 0≤(CL/a)*E := mul_nonneg (div_nonneg hCL ha.le) hE
  have hTc : 0≤(CT/a)*E := mul_nonneg (div_nonneg hCT ha.le) hE
  have hLscale : L≤((CL/a)*E)*R := by
    have hh := mul_le_mul_of_nonneg_left hRlower hLc
    have hh' : CL*w*E≤((CL/a)*E)*(R/n) := by
      convert hh using 1 <;> field_simp [ha.ne'] <;> ring
    have hb := mul_le_mul_of_nonneg_right (hL.trans hh') hn.le
    convert hb using 1 <;> field_simp [hn.ne'] <;> ring
  have hTscale : T≤((CT/a)*E)*W := by
    have hh := mul_le_mul_of_nonneg_left hWlower hTc
    have hh' : CT*w*E≤Z*(((CT/a)*E)*W) := by
      convert hh using 1 <;> field_simp [ha.ne'] <;> ring
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hZ
    linarith only [hh,hT.trans hh']
  have hscaled : W*R-G≤(((CL+CT)/a)*E)*(W*R) := by
    calc
      _ ≤ W*L+R*T := hdef
      _ ≤ W*(((CL/a)*E)*R)+R*(((CT/a)*E)*W) :=
        add_le_add (mul_le_mul_of_nonneg_left hLscale hW.le)
          (mul_le_mul_of_nonneg_left hTscale hR.le)
      _ = _ := by ring
  have hidentity : 1-G/(W*R)=(W*R-G)/(W*R) := by
    field_simp [hWR.ne']
  rw [hidentity]
  exact ⟨div_nonneg hdef0 hWR.le,(div_le_iff₀ hWR).2 hscaled⟩

private theorem actual_jump_ordered_deficit_bound :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        0≤1-GJ p i/(WJ p*RJ p i) ∧
          1-GJ p i/(WJ p*RJ p i)≤C*Real.exp (-c*K p) := by
  classical
  obtain ⟨a,Ka,ha,hKa,hlower⟩ := actual_four_normalized_marginals_lower
  obtain ⟨CL,cL,KL,hCL,hcL,hKL,hleft⟩ := actual_jump_outer_resistance_tail
  obtain ⟨CT,cT,KT,hCT,hcT,hKT,htail⟩ := actual_discrete_centered_well_tail
  let c := min cL cT
  refine ⟨(CL+CT)/a,c,max Ka (max KL KT),by positivity,lt_min hcL hcT,
    hKa.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hKaP : Ka≤K p := (le_max_left Ka _).trans hp
  have hrest : max KL KT≤K p := (le_max_right Ka _).trans hp
  have hKLP : KL≤K p := (le_max_left KL KT).trans hrest
  have hKTP : KT≤K p := (le_max_right KL KT).trans hrest
  have hK : 1≤K p := hKa.trans hKaP
  have hKnon : 0≤K p := (by norm_num : (0:ℝ)≤1).trans hK
  let n : ℝ := p.N
  let Z := Real.exp (n*wellF p)
  let E := Real.exp (-c*K p)
  let L := ∑ k∈(Finset.Ico i.val.val (b p)).filter
    (fun k=>CurieWeiss.edgeMidpoint p.N k< -s p/2),
      (Cnormal p/h p)*CurieWeiss.edgeResistance p.N k (beta p)
  let J := (Finset.range (b p)).filter
    (fun j=> -s p/2<CurieWeiss.magnetization p.N j)
  let O := (Finset.range (b p)).filter
    (fun j=>Real.sqrt p.delta/4 < |CurieWeiss.magnetization p.N j+s p|)
  let raww : ℕ→ℝ := fun j=>(h p/Cnormal p)*CurieWeiss.stateWeight p.N j (beta p)
  let T := ∑ j∈J,raww j
  have hn : 0<n := Nat.cast_pos.mpr p.N_pos
  have hw : 0<w p := w_pos p
  have hZ : 0<Z := Real.exp_pos _
  have hE : 0≤E := (Real.exp_pos _).le
  have hleftExp : Real.exp (-cL*K p)≤E := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_left cL cT) hKnon
    dsimp only [c]
    nlinarith only [hh]
  have htailExp : Real.exp (-cT*K p)≤E := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_right cL cT) hKnon
    dsimp only [c]
    nlinarith only [hh]
  have hL : L/n≤CL*w p*E :=
    (hleft p i hKLP).trans (mul_le_mul_of_nonneg_left hleftExp (mul_nonneg hCL.le hw.le))
  have hs := s_mem_Ioo p
  have hr := Real.sqrt_nonneg p.delta
  have hrpos := Real.sqrt_pos.mpr p.delta_pos
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hs2 := CurieWeiss.root_sq_ge_two_delta p.delta (s p) p.delta_pos p.delta_le hs
    (well_characterization p.delta p.delta_pos p.delta_le).1.2
  have hsroot : Real.sqrt p.delta≤s p := by nlinarith only [hr,hr2,hs2,hs.1]
  have hJO : J⊆O := by
    intro j hj
    obtain ⟨hjr,hcut⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjr,?_⟩
    have hx : Real.sqrt p.delta/4<CurieWeiss.magnetization p.N j+s p := by
      linarith only [hcut,hsroot,hrpos]
    exact hx.trans_le (le_abs_self _)
  have hrawnon (j : ℕ) (hj : j∈O) : 0≤raww j := by
    have hjb := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hbN : b p≤p.N := Nat.div_le_self p.N 2
    have hjN : j≤p.N := by omega
    exact mul_nonneg (div_nonneg (h_pos p).le (Cnormal_pos p).le)
      (CurieWeiss.stateWeight_pos p.N j (beta p) hjN).le
  have hmass : T≤∑ j∈O,raww j :=
    Finset.sum_le_sum_of_subset_of_nonneg hJO (fun j hj _=>hrawnon j hj)
  have hT : Z*T≤CT*w p*E := by
    calc
      _ ≤ Z*(∑ j∈O,raww j) := mul_le_mul_of_nonneg_left hmass hZ.le
      _ ≤ CT*w p*Real.exp (-cT*K p) := htail p hKTP
      _ ≤ _ := mul_le_mul_of_nonneg_left htailExp (mul_nonneg hCT.le hw.le)
  have hlow := hlower p i hKaP
  have hsplit := actual_jump_ordered_deficit_split p i (-s p/2)
  exact ordered_jump_relative_scalar a (w p) n Z (WJ p) (RJ p i) (GJ p i) L T CL CT E
    ha hw hn hZ hCL.le hCT.le hE hlow.1 hlow.2.2.1 hL hT hsplit.1 hsplit.2

private theorem actual_diffusion_ordered_deficit_bound :
    ∃ C c K0:ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    ∀ (p:CurieWeiss.Physical.Parameters) (i:CurieWeiss.Physical.Initial p),
      K0≤CurieWeiss.Physical.K p →
      0≤1-CurieWeiss.Physical.GD p i/(CurieWeiss.Physical.WD p*CurieWeiss.Physical.RD p i) ∧
      1-CurieWeiss.Physical.GD p i/(CurieWeiss.Physical.WD p*CurieWeiss.Physical.RD p i)≤
        C*Real.exp (-c*CurieWeiss.Physical.K p) := by
  obtain ⟨q,Kq,hq,hKq,hlower⟩:=actual_four_normalized_marginals_lower
  obtain ⟨Ct,c,Kt,hCt,hc,hKt,htails⟩:=actual_diffusion_separator_tails
  refine ⟨2*Ct/q,c,max Kq Kt,by positivity,hc,hKq.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hqP:Kq≤CurieWeiss.Physical.K p:=(le_max_left _ _).trans hp
  have htP:Kt≤CurieWeiss.Physical.K p:=(le_max_right _ _).trans hp
  have hK:1≤CurieWeiss.Physical.K p:=hKq.trans hqP
  let n:ℝ:=p.N
  let Z:ℝ:=Real.exp (n*CurieWeiss.Physical.wellU p)
  let W:ℝ:=CurieWeiss.Physical.WD p
  let R:ℝ:=CurieWeiss.Physical.RD p i
  let G:ℝ:=CurieWeiss.Physical.GD p i
  let t:ℝ:= -CurieWeiss.Physical.s p/2
  let w:ℝ→ℝ:=fun x=>(CurieWeiss.exactAmplitude p.N (CurieWeiss.Physical.beta p) x)⁻¹ *
    Real.exp (-(n*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x))
  let r:ℝ→ℝ:=fun x=>n*Real.exp (n*CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) x)
  let L:ℝ:=∫ y in CurieWeiss.Physical.position p i.val..t,r y
  let T:ℝ:=∫ x in t..0,w x
  let E:ℝ:=Real.exp (-c*CurieWeiss.Physical.K p)
  let A:ℝ:=(Ct/q)*E
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have hZ:0<Z:=Real.exp_pos _
  have hE:0≤E:=(Real.exp_pos _).le
  have hA:0≤A:=mul_nonneg (div_nonneg hCt.le hq.le) hE
  have hW:0<W:=CurieWeiss.Physical.WD_pos p
  have hR:0<R:=CurieWeiss.Physical.RD_pos p i hK
  have hWR:0<W*R:=mul_pos hW hR
  have hWlower:q*CurieWeiss.Physical.w p≤Z*W:=(hlower p i hqP).2.1
  have hRlower:q*CurieWeiss.Physical.w p≤R/n:=(hlower p i hqP).2.2.2
  have hT:Z*T≤Ct*CurieWeiss.Physical.w p*E:=(htails p i htP).1
  have hL:L/n≤Ct*CurieWeiss.Physical.w p*E:=(htails p i htP).2
  have hdef:0≤W*R-G ∧ W*R-G≤W*L+R*T:=actual_diffusion_ordered_deficit p i hK
  -- Exact n cancellation uses the outer tail as L/n, not as L.
  have hLscale:L≤A*R:=by
    have hm:=mul_le_mul_of_nonneg_left hRlower hA
    have hm':Ct*CurieWeiss.Physical.w p*E≤A*(R/n):=by
      convert hm using 1 <;>dsimp only [A] <;>field_simp [hq.ne'] <;>ring
    have hh:=mul_le_mul_of_nonneg_right (hL.trans hm') hn.le
    convert hh using 1 <;>field_simp [hn.ne'] <;>ring
  -- Exact Z cancellation uses the centered inner tail Z*T.
  have hTscale:T≤A*W:=by
    have hm:=mul_le_mul_of_nonneg_left hWlower hA
    have hm':Ct*CurieWeiss.Physical.w p*E≤Z*(A*W):=by
      convert hm using 1 <;>dsimp only [A] <;>field_simp [hq.ne'] <;>ring
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hZ
    linarith only [hh,hT.trans hm']
  have hscaled:W*R-G≤((2*Ct/q)*E)*(W*R):=by
    calc
      _ ≤ W*L+R*T:=hdef.2
      _ ≤ W*(A*R)+R*(A*W):=
        add_le_add (mul_le_mul_of_nonneg_left hLscale hW.le)
          (mul_le_mul_of_nonneg_left hTscale hR.le)
      _ = _:=by dsimp only [A];ring
  have hidentity:1-G/(W*R)=(W*R-G)/(W*R):=by
    field_simp [hWR.ne'] <;>ring
  change 0≤1-G/(W*R) ∧ 1-G/(W*R)≤(2*Ct/q)*E
  rw [hidentity]
  exact ⟨div_nonneg hdef.1 hWR.le,(div_le_iff₀ hWR).2 hscaled⟩

-- Constants C=2*Ct/q,c=the common separator decay,K0=max(Kq,Kt) precede p,i.
-- Actual positivity comes from physical WD_pos/RD_pos. The normalized lower
-- quantities are exactly Z*WD and RD/N, matching both actual tail normalizations.
                                                                               

private theorem relative_pair_from_actual_reference
    (a w C E A B ref : ℝ) (ha : 0<a) (hw : 0<w)
    (hC : 0≤C) (hE : 0≤E) (hB : a*w≤B)
    (hAerr : |A-ref|≤C*w*E) (hBerr : |B-ref|≤C*w*E) :
    |A/B-1|≤(2*C/a)*E := by
  have hBpos : 0<B := lt_of_lt_of_le (mul_pos ha hw) hB
  have hdiff : |A-B|≤2*C*w*E := by
    have h := (abs_sub_le A ref B).trans
      (add_le_add hAerr (by simpa only [abs_sub_comm] using hBerr))
    nlinarith only [h]
  have hden := mul_le_mul_of_nonneg_left hB
    (show 0≤(2*C/a)*E by positivity)
  have hscaled : 2*C*w*E≤((2*C/a)*E)*B := by
    convert hden using 1 <;> field_simp [ha.ne'] <;> ring
  have heq : A/B-1=(A-B)/B := by field_simp [hBpos.ne']
  rw [heq,abs_div,abs_of_pos hBpos]
  exact (div_le_iff₀ hBpos).2 (hdiff.trans hscaled)

private theorem actual_relative_marginal_pair :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        0<(Real.exp ((p.N:ℝ)*wellF p)*WJ p)/(Real.exp ((p.N:ℝ)*wellU p)*WD p) ∧
        0<RJ p i/RD p i ∧
        |(Real.exp ((p.N:ℝ)*wellF p)*WJ p)/(Real.exp ((p.N:ℝ)*wellU p)*WD p)-1|≤
          C*(1/(p.N:ℝ)+Real.exp (-c*K p)) ∧
        |RJ p i/RD p i-1|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨Cj,cj,Kj,hCj,hcj,hKj,hWJ⟩ := actual_discrete_centered_well_mass_matching
  obtain ⟨Cd,cd,Kd,hCd,hcd,hKd,hWD⟩ := actual_diffusion_well_mass_comparison
  obtain ⟨Cr,Kr,hCr,hKr,hRJ⟩ := actual_jump_resistance_marginal
  obtain ⟨Cs,Ks,hCs,hKs,hRD⟩ := actual_diffusion_resistance_comparison
  obtain ⟨a,Ka,ha,hKa,hlower⟩ := actual_four_normalized_marginals_lower
  let S := Cj+Cd+Cr+Cs
  let c := min cj cd
  have hS : 0<S := by dsimp only [S]; positivity
  refine ⟨2*S/a,c,max Ka (max Kj (max Kd (max Kr Ks))),by positivity,lt_min hcj hcd,
    hKa.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hKaP : Ka≤K p := (le_max_left Ka _).trans hp
  have hrest1 : max Kj (max Kd (max Kr Ks))≤K p := (le_max_right Ka _).trans hp
  have hKjP : Kj≤K p := (le_max_left Kj _).trans hrest1
  have hrest2 : max Kd (max Kr Ks)≤K p := (le_max_right Kj _).trans hrest1
  have hKdP : Kd≤K p := (le_max_left Kd _).trans hrest2
  have hrest3 : max Kr Ks≤K p := (le_max_right Kd _).trans hrest2
  have hKrP : Kr≤K p := (le_max_left Kr Ks).trans hrest3
  have hKsP : Ks≤K p := (le_max_right Kr Ks).trans hrest3
  have hK : 1≤K p := hKa.trans hKaP
  have hKnon : 0≤K p := (by norm_num : (0:ℝ)≤1).trans hK
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  have hw := w_pos p
  let E := 1/(p.N:ℝ)+Real.exp (-c*K p)
  let A := Real.exp ((p.N:ℝ)*wellF p)*WJ p
  let B := Real.exp ((p.N:ℝ)*wellU p)*WD p
  let IW := ∫ x in completeWellRegion p,(Real.sqrt (1-x^2))⁻¹*
    Real.exp (-((p.N:ℝ)*(CurieWeiss.entropyPotential (beta p) x-wellF p)))
  let IR := ∫ x in position p i.val..0,Real.cosh (beta p*x)*
    Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)
  have hE : 0≤E := by dsimp only [E]; positivity
  have hNpart : 1/(p.N:ℝ)≤E := by
    dsimp only [E]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hjexp : Real.exp (-cj*K p)≤Real.exp (-c*K p) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left cj cd) hKnon
    dsimp only [c]
    nlinarith only [h]
  have hdexp : Real.exp (-cd*K p)≤Real.exp (-c*K p) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right cj cd) hKnon
    dsimp only [c]
    nlinarith only [h]
  have hCjS : Cj≤S := by dsimp only [S]; linarith only [hCd,hCr,hCs]
  have hCdS : Cd≤S := by dsimp only [S]; linarith only [hCj,hCr,hCs]
  have hCrS : Cr≤S := by dsimp only [S]; linarith only [hCj,hCd,hCs]
  have hCsS : Cs≤S := by dsimp only [S]; linarith only [hCj,hCd,hCr]
  have hcommon (m ref C er : ℝ) (hCS : C≤S) (her0 : 0≤er) (herE : er≤E)
      (herr : |m-ref|≤C*w p*er) : |m-ref|≤S*w p*E :=
    herr.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCS hw.le) herE her0
      (mul_nonneg hS.le hw.le))
  have hAe : |A-IW|≤S*w p*E := hcommon A IW Cj
    (1/(p.N:ℝ)+Real.exp (-cj*K p)) hCjS (by positivity)
    (add_le_add le_rfl hjexp) (hWJ p hKjP)
  have hBe : |B-IW|≤S*w p*E := hcommon B IW Cd
    (1/(p.N:ℝ)+Real.exp (-cd*K p)) hCdS (by positivity)
    (add_le_add le_rfl hdexp) (hWD p hKdP)
  have hRJe : |RJ p i/(p.N:ℝ)-IR|≤S*w p*E := hcommon _ IR Cr
    (1/(p.N:ℝ)) hCrS (one_div_pos.mpr hn).le hNpart ((hRJ p i hKrP).trans_eq (by ring))
  have hRDe : |RD p i/(p.N:ℝ)-IR|≤S*w p*E := hcommon _ IR Cs
    (1/(p.N:ℝ)) hCsS (one_div_pos.mpr hn).le hNpart ((hRD p i hKsP).trans_eq (by ring))
  have hl := hlower p i hKaP
  have hA : 0<A := lt_of_lt_of_le (mul_pos ha hw) hl.1
  have hB : 0<B := lt_of_lt_of_le (mul_pos ha hw) hl.2.1
  have hRJn : 0<RJ p i/(p.N:ℝ) := lt_of_lt_of_le (mul_pos ha hw) hl.2.2.1
  have hRDn : 0<RD p i/(p.N:ℝ) := lt_of_lt_of_le (mul_pos ha hw) hl.2.2.2
  have hRDpos : 0<RD p i := by
    by_contra h
    have hh := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hn.le
    linarith only [hh,hRDn]
  have hratio : (RJ p i/(p.N:ℝ))/(RD p i/(p.N:ℝ))=RJ p i/RD p i := by
    field_simp [hn.ne',hRDpos.ne']
  have hmass := relative_pair_from_actual_reference a (w p) S E A B IW ha hw hS.le hE
    hl.2.1 hAe hBe
  have hres := relative_pair_from_actual_reference a (w p) S E
    (RJ p i/(p.N:ℝ)) (RD p i/(p.N:ℝ)) IR ha hw hS.le hE hl.2.2.2 hRJe hRDe
  rw [hratio] at hres
  refine ⟨div_pos hA hB,?_,hmass,hres⟩
  rw [←hratio]
  exact div_pos hRJn hRDn

private theorem actual_marginal_log_pair :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        |Real.log ((Real.exp ((p.N:ℝ)*wellF p)*WJ p)/
          (Real.exp ((p.N:ℝ)*wellU p)*WD p))|+
        |Real.log (RJ p i/RD p i)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨B,c,Kb,hB,hc,hKb,hpair⟩ := actual_relative_marginal_pair
  obtain ⟨Ke,hKe,hepsilon⟩ := physical_error_epsilon_threshold c (1/(2*B)) hc (by positivity)
  refine ⟨4*B,c,max Kb Ke,by positivity,hc,hKb.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hKbP : Kb≤K p := (le_max_left Kb Ke).trans hp
  have hKeP : Ke≤K p := (le_max_right Kb Ke).trans hp
  let E := 1/(p.N:ℝ)+Real.exp (-c*K p)
  have hsmall : B*E≤1/2 := by
    calc
      _ ≤ B*(1/(2*B)) := mul_le_mul_of_nonneg_left (hepsilon p hKeP) hB.le
      _ = 1/2 := by field_simp [hB.ne']
  obtain ⟨hwm,hrm,hwe,hre⟩ := hpair p i hKbP
  have hW := hybrid_abs_log_le_twice hwm hwe hsmall
  have hR := hybrid_abs_log_le_twice hrm hre hsmall
  have hh := add_le_add hW hR
  convert hh using 1 <;> (try dsimp only [E]) <;> ring


private theorem actual_well_center_identity (p:CurieWeiss.Physical.Parameters) :
    (p.N:ℝ)*(CurieWeiss.Physical.wellU p-CurieWeiss.Physical.wellF p)=
      (p.N:ℝ)*CurieWeiss.limitingBarrierDifference
        (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)+
      CurieWeiss.Hybrid.finiteResidual p (CurieWeiss.Physical.wellCoordinate p) := by
  have hU:=CurieWeiss.Hybrid.adjusted_eq_limiting_add_residual p (CurieWeiss.Physical.wellCoordinate p)
  change CurieWeiss.Physical.wellU p=
    CurieWeiss.Hybrid.limitingPotential p (CurieWeiss.Physical.wellCoordinate p)+
      CurieWeiss.Hybrid.finiteResidual p (CurieWeiss.Physical.wellCoordinate p)/(p.N:ℝ) at hU
  have hL:=CurieWeiss.Hybrid.limitingPotential_well_sub_F p
  have hn:(p.N:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.N_pos)
  calc
    _ = (p.N:ℝ)*(CurieWeiss.Hybrid.limitingPotential p (CurieWeiss.Physical.wellCoordinate p)-
        CurieWeiss.Physical.wellF p)+
        CurieWeiss.Hybrid.finiteResidual p (CurieWeiss.Physical.wellCoordinate p) := by
      rw [hU]
      field_simp [hn] <;>ring
    _ = _:=by rw [hL]


private theorem actual_first_center_green_comparison :
    ∃ C c K0 : ℝ, 0<C ∧ 0<c ∧ 1≤K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0≤K p →
        0<GJ p i ∧ 0<GD p i ∧
        |Real.log (GJ p i/GD p i)-(p.N:ℝ)*(wellU p-wellF p)|≤
          C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨Cm,cm,Km,hCm,hcm,hKm,hmarg⟩ := actual_marginal_log_pair
  obtain ⟨Cj,cj,Kj,hCj,hcj,hKj,hjump⟩ := actual_jump_ordered_deficit_bound
  obtain ⟨Cd,cd,Kd,hCd,hcd,hKd,hdiff⟩ := actual_diffusion_ordered_deficit_bound
  let c := min cm (min cj cd)
  let S := Cm+Cj+Cd
  have hc : 0<c := lt_min hcm (lt_min hcj hcd)
  have hS : 0<S := by dsimp only [S]; positivity
  obtain ⟨Ke,hKe,heps⟩ := physical_error_epsilon_threshold c (1/(2*S)) hc (by positivity)
  let Kbase := max Km (max Kj Kd)
  refine ⟨Cm+2*Cj+2*Cd,c,max Ke Kbase,by positivity,hc,hKe.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hKeP : Ke≤K p := (le_max_left Ke Kbase).trans hp
  have hbase : Kbase≤K p := (le_max_right Ke Kbase).trans hp
  have hKmP : Km≤K p := (le_max_left Km _).trans hbase
  have hrest : max Kj Kd≤K p := (le_max_right Km _).trans hbase
  have hKjP : Kj≤K p := (le_max_left Kj Kd).trans hrest
  have hKdP : Kd≤K p := (le_max_right Kj Kd).trans hrest
  have hK : 1≤K p := hKm.trans hKmP
  have hKnon : 0≤K p := (by norm_num : (0:ℝ)≤1).trans hK
  have hn : (0:ℝ)<p.N := Nat.cast_pos.mpr p.N_pos
  let E := 1/(p.N:ℝ)+Real.exp (-c*K p)
  let qJ := GJ p i/(WJ p*RJ p i)
  let qD := GD p i/(WD p*RD p i)
  let lm := Real.log ((Real.exp ((p.N:ℝ)*wellF p)*WJ p)/
    (Real.exp ((p.N:ℝ)*wellU p)*WD p))
  let lr := Real.log (RJ p i/RD p i)
  let lj := Real.log qJ
  let ld := Real.log qD
  have hE : 0≤E := by dsimp only [E]; positivity
  have hexppart : Real.exp (-c*K p)≤E := by
    dsimp only [E]
    exact le_add_of_nonneg_left (one_div_pos.mpr hn).le
  have hcmle : c≤cm := min_le_left _ _
  have hcjle : c≤cj := (min_le_right cm (min cj cd)).trans (min_le_left cj cd)
  have hcdle : c≤cd := (min_le_right cm (min cj cd)).trans (min_le_right cj cd)
  have hweak (d : ℝ) (hcd : c≤d) : Real.exp (-d*K p)≤Real.exp (-c*K p) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hcd hKnon
    nlinarith only [h]
  have hsharedsmall : S*E≤1/2 := by
    calc
      _ ≤ S*(1/(2*S)) := mul_le_mul_of_nonneg_left (heps p hKeP) hS.le
      _ = 1/2 := by field_simp [hS.ne']
  have hCjS : Cj≤S := by dsimp only [S]; linarith only [hCm,hCd]
  have hCdS : Cd≤S := by dsimp only [S]; linarith only [hCm,hCj]
  have hJtoE : Cj*Real.exp (-cj*K p)≤Cj*E :=
    mul_le_mul_of_nonneg_left ((hweak cj hcjle).trans hexppart) hCj.le
  have hDtoE : Cd*Real.exp (-cd*K p)≤Cd*E :=
    mul_le_mul_of_nonneg_left ((hweak cd hcdle).trans hexppart) hCd.le
  have hJsmall : Cj*Real.exp (-cj*K p)≤1/2 :=
    (hJtoE.trans (mul_le_mul_of_nonneg_right hCjS hE)).trans hsharedsmall
  have hDsmall : Cd*Real.exp (-cd*K p)≤1/2 :=
    (hDtoE.trans (mul_le_mul_of_nonneg_right hCdS hE)).trans hsharedsmall
  have hqJ : 0<qJ := div_pos (GJ_pos p i hK) (mul_pos (WJ_pos p) (RJ_pos p i hK))
  have hqD : 0<qD := div_pos (GD_pos p i hK) (mul_pos (WD_pos p) (RD_pos p i hK))
  have hj := hjump p i hKjP
  have hd := hdiff p i hKdP
  have hJabs : |qJ-1|≤Cj*Real.exp (-cj*K p) := by
    rw [abs_of_nonpos (by linarith only [hj.1] : qJ-1≤0)]
    linarith only [hj.2]
  have hDabs : |qD-1|≤Cd*Real.exp (-cd*K p) := by
    rw [abs_of_nonpos (by linarith only [hd.1] : qD-1≤0)]
    linarith only [hd.2]
  have hLJ : |lj|≤2*Cj*E := by
    have h := hybrid_abs_log_le_twice hqJ hJabs hJsmall
    exact (h.trans (mul_le_mul_of_nonneg_left hJtoE (by norm_num : (0:ℝ)≤2))).trans_eq
      (by ring)
  have hLD : |ld|≤2*Cd*E := by
    have h := hybrid_abs_log_le_twice hqD hDabs hDsmall
    exact (h.trans (mul_le_mul_of_nonneg_left hDtoE (by norm_num : (0:ℝ)≤2))).trans_eq
      (by ring)
  have hLM : |lm|+|lr|≤Cm*E :=
    (hmarg p i hKmP).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hweak cm hcmle)) hCm.le)
  have hdecomp : Real.log (GJ p i/GD p i)-(p.N:ℝ)*(wellU p-wellF p)=lm+lr+lj-ld :=
    hybrid_exact_green_log_decomposition p i hK
  refine ⟨GJ_pos p i hK,GD_pos p i hK,?_⟩
  rw [hdecomp]
  calc
    _ ≤ |lm+lr+lj|+|ld| := abs_sub _ _
    _ ≤ (|lm+lr|+|lj|)+|ld| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|lm|+|lr|)+|lj|)+|ld| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ (Cm*E+2*Cj*E)+2*Cd*E := add_le_add (add_le_add hLM hLJ) hLD
    _ = _ := by ring

public theorem result :
    ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
    ∀ (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      0 < CurieWeiss.Physical.GJ p i ∧ 0 < CurieWeiss.Physical.GD p i ∧
      |Real.log (CurieWeiss.Physical.GJ p i / CurieWeiss.Physical.GD p i) -
        (p.N : ℝ) * (CurieWeiss.Physical.wellU p - CurieWeiss.Physical.wellF p)| ≤
          C * (1 / (p.N : ℝ) + Real.exp (-c * CurieWeiss.Physical.K p)) ∧
      |Real.log (CurieWeiss.Physical.GJ p i / CurieWeiss.Physical.GD p i) -
        (p.N : ℝ) * CurieWeiss.limitingBarrierDifference
          (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p) +
        CurieWeiss.Physical.beta p *
          CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)| ≤
          C * (1 / (p.N : ℝ) + Real.exp (-c * CurieWeiss.Physical.K p)) := by
  obtain ⟨Cf,cf,Kf,hCf,hcf,hKf,hfirst⟩:=actual_first_center_green_comparison
  obtain ⟨Cr,Kr,hCr,hKr,hresidual⟩:=CurieWeiss.Hybrid.residual_uniform_bounds
  refine ⟨Cf+Cr,cf,max Kf Kr,add_pos hCf hCr,hcf,hKf.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hfP:Kf≤CurieWeiss.Physical.K p:=(le_max_left _ _).trans hp
  have hrP:Kr≤CurieWeiss.Physical.K p:=(le_max_right _ _).trans hp
  have hf:=hfirst p i hfP
  have hr:=(hresidual p hrP).2
  let n:ℝ:=p.N
  let ell:ℝ:=Real.log (CurieWeiss.Physical.GJ p i/CurieWeiss.Physical.GD p i)
  let er:ℝ:=1/n+Real.exp (-cf*CurieWeiss.Physical.K p)
  let R:ℝ:=CurieWeiss.Hybrid.finiteResidual p (CurieWeiss.Physical.wellCoordinate p)
  let B:ℝ:=CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)
  let D:ℝ:=CurieWeiss.limitingBarrierDifference (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)
  have hn:0<n:=Nat.cast_pos.mpr p.N_pos
  have her:0≤er:=add_nonneg (div_nonneg zero_le_one hn.le) (Real.exp_pos _).le
  have hcenter:n*(CurieWeiss.Physical.wellU p-CurieWeiss.Physical.wellF p)=n*D+R:=
    actual_well_center_identity p
  have hF:|ell-n*(CurieWeiss.Physical.wellU p-CurieWeiss.Physical.wellF p)|≤Cf*er:=hf.2.2
  have hR:|R+CurieWeiss.Physical.beta p*B|≤Cr/n:=hr
  refine ⟨hf.1,hf.2.1,?_,?_⟩
  · exact hF.trans (mul_le_mul_of_nonneg_right (by linarith only [hCr]:Cf≤Cf+Cr) her)
  · change |ell-n*D+CurieWeiss.Physical.beta p*B|≤(Cf+Cr)*er
    have heq:ell-n*D+CurieWeiss.Physical.beta p*B=
        (ell-n*(CurieWeiss.Physical.wellU p-CurieWeiss.Physical.wellF p))+
          (R+CurieWeiss.Physical.beta p*B):=by rw [hcenter];ring
    rw [heq]
    have hcross:0≤Cr*Real.exp (-cf*CurieWeiss.Physical.K p):=by positivity
    calc
      _ ≤ |ell-n*(CurieWeiss.Physical.wellU p-CurieWeiss.Physical.wellF p)|+
          |R+CurieWeiss.Physical.beta p*B|:=abs_add_le _ _
      _ ≤ Cf*er+Cr/n:=add_le_add hF hR
      _ = (Cf+Cr)*er-Cr*Real.exp (-cf*CurieWeiss.Physical.K p) := by dsimp only [er]; ring
      _ ≤ _ := sub_le_self _ hcross


-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.JointGreenComparison
