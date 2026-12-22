module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Canonical.Pilot.PhaseLocalization
import Mathlib.Analysis.Calculus.Deriv.Shift
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalWellGeometry
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
private theorem actual_root_eq (p : Parameters) (u : ℝ)
    (hu : ∀ y : ℝ, 0<y ∧ y<1 ∧
      -CurieWeiss.exactDrift p.N (1+p.delta) y /
        CurieWeiss.exactAmplitude p.N (1+p.delta) y=0 → y=u)
    (r t : ℝ)
    (hr0 : 0<r) (hr1 : r<1)
    (hr : CurieWeiss.effectiveTanh p.N (beta p) r=r)
    (ht0 : 0<t) (ht1 : t<1)
    (ht : CurieWeiss.effectiveTanh p.N (beta p) t=t) : r=t := by
  have hz (x : ℝ) (hx0 : 0<x) (hx1 : x<1)
      (hx : CurieWeiss.effectiveTanh p.N (beta p) x=x) :
      -CurieWeiss.exactDrift p.N (1+p.delta) x /
        CurieWeiss.exactAmplitude p.N (1+p.delta) x=0 := by
    rw [CurieWeiss.exact_potential_slope p.N (1+p.delta) x p.N_pos
      (by linarith only [hx0]) hx1.le]
    change (x-CurieWeiss.effectiveTanh p.N (beta p) x)/
      (1-x*CurieWeiss.effectiveTanh p.N (beta p) x)=0
    rw [hx,sub_self,zero_div]
  exact (hu r ⟨hr0,hr1,hz r hr0 hr1 hr⟩).trans
    (hu t ⟨ht0,ht1,hz t ht0 ht1 ht⟩).symm

private theorem second_derivative_even (f : ℝ→ℝ) (he : ∀ x, f (-x)=f x) (x : ℝ) :
    deriv (deriv f) (-x)=deriv (deriv f) x := by
  have hf : (fun y => f (-y))=f := funext he
  have hg (t : ℝ) : deriv f (-t) = -deriv f t := by
    have h := congrArg (fun g : ℝ→ℝ => deriv g t) hf
    rw [deriv_comp_neg] at h
    linarith only [h]
  have hgg : (fun y => deriv f (-y))=(fun y => -deriv f y) := funext hg
  have h := congrArg (fun g : ℝ→ℝ => deriv g x) hgg
  rw [deriv_comp_neg,deriv.fun_neg] at h
  linarith only [h]

public theorem result :
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧ ∀ p : Parameters, K0 ≤ K p →
  (∃! r : ℝ, 0 < r ∧ r < 1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r = r) ∧
  ∀ r : ℝ, 0 < r → r < 1 → CurieWeiss.effectiveTanh p.N (beta p) r = r →
    Real.sqrt (2*p.delta) < r ∧ r < s p ∧
    deriv (CurieWeiss.exactPotential p.N (beta p)) r = 0 ∧
    0 < deriv (deriv (CurieWeiss.exactPotential p.N (beta p))) r ∧
    0 ≤ s p^2-r^2 ∧ s p^2-r^2 ≤ 6*(CurieWeiss.finiteQ p.N (beta p)) ∧
    0 ≤ s p-r ∧ s p-r ≤ C*(CurieWeiss.finiteQ p.N (beta p))/Real.sqrt p.delta ∧
    0 ≤ CurieWeiss.exactPotential p.N (beta p) (s p)-CurieWeiss.exactPotential p.N (beta p) (r) ∧
    CurieWeiss.exactPotential p.N (beta p) (s p)-CurieWeiss.exactPotential p.N (beta p) (r) ≤ 12*(CurieWeiss.finiteQ p.N (beta p))^2 ∧
    CurieWeiss.effectiveTanh p.N (beta p) (-r) = -r ∧
    CurieWeiss.exactPotential p.N (beta p) (-r) = CurieWeiss.exactPotential p.N (beta p) (r) ∧
    deriv (CurieWeiss.exactPotential p.N (beta p)) (-r) = 0 ∧
    0 < deriv (deriv (CurieWeiss.exactPotential p.N (beta p))) (-r) ∧
    (∀ x ∈ Icc (-1:ℝ) 1, CurieWeiss.exactPotential p.N (beta p) (r) ≤ CurieWeiss.exactPotential p.N (beta p) (x)) := by
  obtain ⟨Ku,hKu,hunique⟩ := CurieWeiss.Physical.finite_well_existsUnique
  refine ⟨6,max Ku 1,by norm_num,(le_max_right _ _),?_⟩
  intro p hp
  have hpu : Ku≤K p := (le_max_left _ _).trans hp
  have hp1 : 1≤K p := (le_max_right _ _).trans hp
  obtain ⟨u,hu,huq⟩ := hunique p hpu
  obtain ⟨t,ht0,hts,ht,ht2,htcurv,htshift0,htshift⟩ :=
    CurieWeiss.Hybrid.physical_finite_well_exists_positive_curvature p hp1
  have hs := (well_characterization p.delta p.delta_pos p.delta_le).1.1
  have ht1 : t<1 := hts.trans hs.2
  have same := actual_root_eq p u
  refine ⟨⟨t,⟨ht0,ht1,ht⟩,fun r hr =>
    same huq r t hr.1 hr.2.1 hr.2.2 ht0 ht1 ht⟩,?_⟩
  intro r hr0 hr1 hr
  have he : t=r := same huq t r ht0 ht1 ht hr0 hr1 hr
  subst t
  obtain ⟨a,halo,has,ha0,ha1,ha,hgap0,hgap⟩ :=
    CurieWeiss.Hybrid.physical_finite_well_exists_six_q p hp1
  have hea : a=r := same huq a r ha0 ha1 ha hr0 hr1 hr
  subst a
  have hsqrt : Real.sqrt (2*p.delta)<r := by
    have h0 := Real.sqrt_nonneg (2*p.delta)
    have hsq := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) p.delta_pos.le)
    nlinarith only [ht2,h0,hsq,hr0]
  have hz : -CurieWeiss.exactDrift p.N (beta p) r /
      CurieWeiss.exactAmplitude p.N (beta p) r=0 := by
    rw [CurieWeiss.exact_potential_slope p.N (beta p) r p.N_pos
      (by linarith only [hr0]) hr1.le,hr,sub_self,zero_div]
  have hzm : -CurieWeiss.exactDrift p.N (beta p) (-r) /
      CurieWeiss.exactAmplitude p.N (beta p) (-r)=0 := by
    rw [CurieWeiss.exactDrift_odd,CurieWeiss.exactAmplitude_even,neg_neg]
    simpa only [neg_div,neg_neg,neg_zero] using congrArg Neg.neg hz
  have hm : (-r)∈Ioo (-1:ℝ) 1 := ⟨by linarith only [hr1],by linarith only [hr0]⟩
  have hnr : CurieWeiss.effectiveTanh p.N (beta p) (-r) = -r := by
    have hden := CurieWeiss.effective_denominator_pos p.N (beta p) (-r) p.N_pos hm.1.le hm.2.le
    rw [CurieWeiss.exact_potential_slope p.N (beta p) (-r) p.N_pos hm.1.le hm.2.le] at hzm
    exact (sub_eq_zero.mp (((div_eq_zero_iff).mp hzm).resolve_right hden.ne')).symm
  have hd : deriv (CurieWeiss.exactPotential p.N (beta p)) r=0 := by
    rw [(CurieWeiss.hasDerivAt_exactPotential p.N (beta p) r p.N_pos ⟨by linarith only [hr0],hr1⟩).deriv]
    exact hz
  have hdm : deriv (CurieWeiss.exactPotential p.N (beta p)) (-r)=0 := by
    rw [(CurieWeiss.hasDerivAt_exactPotential p.N (beta p) (-r) p.N_pos hm).deriv]
    exact hzm
  have hcvneg : 0<deriv (deriv (CurieWeiss.exactPotential p.N (beta p))) (-r) := by
    rw [second_derivative_even _ (CurieWeiss.exactPotential_even p.N (beta p))]
    exact htcurv
  have hsr : 0≤s p-r := sub_nonneg.mpr hts.le
  have hsplus : Real.sqrt p.delta≤s p+r := by linarith only [halo,hts]
  have hlinear : s p-r≤6*(CurieWeiss.finiteQ p.N (beta p))/Real.sqrt p.delta := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr p.delta_pos)).2
    have hh := mul_le_mul_of_nonneg_left hsplus hsr
    have hgap' : s p^2-r^2≤6*CurieWeiss.finiteQ p.N (beta p) := hgap
    nlinarith only [hh,hgap']
  refine ⟨hsqrt,hts,hd,htcurv,hgap0,hgap,hsr,hlinear,htshift0,htshift,
    hnr,CurieWeiss.exactPotential_even _ _ _,hdm,hcvneg,?_⟩
  intro x hx
  have hxa : |x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr hx⟩
  have hquart := CurieWeiss.Physical.finiteV_quartic_bound p hp1 r ⟨hr0,hr1⟩ hr |x| hxa
  have hzero : 0≤(CurieWeiss.Physical.finiteCurvatureBase^2/24)*(|x|^2-r^2)^2 := by positivity
  have habs : CurieWeiss.exactPotential p.N (beta p) |x| =
      CurieWeiss.exactPotential p.N (beta p) x := by
    by_cases hx0 : 0≤x
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg (lt_of_not_ge hx0),CurieWeiss.exactPotential_even]
  change _ ≤ CurieWeiss.exactPotential p.N (beta p) |x| -
    CurieWeiss.exactPotential p.N (beta p) r at hquart
  rw [habs] at hquart
  linarith only [hquart,hzero]

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalWellGeometry
