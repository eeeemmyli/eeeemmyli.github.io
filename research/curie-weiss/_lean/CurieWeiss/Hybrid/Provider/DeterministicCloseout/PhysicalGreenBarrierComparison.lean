module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalGreenBarrierComparison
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

public theorem result :
  ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
  ∀ p : Parameters, K0 ≤ K p →
  (∃! r : ℝ, 0 < r ∧ r < 1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r = r) ∧
  ∀ r : ℝ, 0 < r → r < 1 → CurieWeiss.effectiveTanh p.N (beta p) r = r →
  ∀ i : Initial p,
    0 < GJ p i ∧ 0 < GD p i ∧
    |Real.log (GJ p i/GD p i) - (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) + Real.log (Real.cosh (beta p*s p))| ≤
      C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨C,c,Kj,hC,hc,hKj,hjoint⟩ := CurieWeiss.Hybrid.hybrid_joint_green_comparison
  obtain ⟨Ku,hKu,hunique⟩ := CurieWeiss.Physical.finite_well_existsUnique
  refine ⟨C+24,c,max Kj Ku,by linarith only [hC],hc,
    hKj.trans (le_max_left _ _),?_⟩
  intro p hp
  have hpj : Kj≤K p := (le_max_left _ _).trans hp
  have hpu : Ku≤K p := (le_max_right _ _).trans hp
  have hp1 : 1≤K p := hKj.trans hpj
  obtain ⟨u,hu,huq⟩ := hunique p hpu
  obtain ⟨t,_,_,ht0,ht1,ht,_,hshift0,hshift⟩ :=
    CurieWeiss.Hybrid.physical_finite_well_exists_barrier_shift p hp1
  have same := actual_root_eq p u
  refine ⟨⟨t,⟨ht0,ht1,ht⟩,fun r hr =>
    same huq r t hr.1 hr.2.1 hr.2.2 ht0 ht1 ht⟩,?_⟩
  intro r hr0 hr1 hr i
  have he : t=r := same huq t r ht0 ht1 ht hr0 hr1 hr
  rw [he] at hshift0 hshift
  have hn : 0<(p.N:ℝ) := Nat.cast_pos.mpr p.N_pos
  have hq := (CurieWeiss.finiteQ_uniform_bounds p.N p.delta p.N_pos p.delta_pos p.delta_le).2.2.2.2
  have hgap : |(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
      CurieWeiss.exactPotential p.N (beta p) r)|≤24/(p.N:ℝ) := by
    have hnon : 0≤(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
      CurieWeiss.exactPotential p.N (beta p) r) := mul_nonneg hn.le hshift0
    rw [abs_of_nonneg hnon]
    calc
      _ ≤ (p.N:ℝ)*(12*(CurieWeiss.finiteQ p.N (beta p))^2) := mul_le_mul_of_nonneg_left hshift hn.le
      _ = 12*((p.N:ℝ)*(CurieWeiss.finiteQ p.N (beta p))^2) := by ring
      _ ≤ 12*(2/(p.N:ℝ)) := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = _ := by ring
  obtain ⟨hJ,hD,herr,_⟩ := hjoint p i hpj
  refine ⟨hJ,hD,?_⟩
  have hid : Real.log (GJ p i/GD p i)-
      (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) r-wellF p)+
      Real.log (Real.cosh (beta p*s p)) =
      (Real.log (GJ p i/GD p i)-(p.N:ℝ)*(wellU p-wellF p))+
      (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
        CurieWeiss.exactPotential p.N (beta p) r) := by
    dsimp only [wellU,U,wellCoordinate,CurieWeiss.adjustedPotential,H]
    field_simp [hn.ne']
    ring
  rw [hid]
  calc
    _ ≤ |Real.log (GJ p i/GD p i)-(p.N:ℝ)*(wellU p-wellF p)|+
      |(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (s p)-
        CurieWeiss.exactPotential p.N (beta p) r)| := abs_add_le _ _
    _ ≤ C*(1/(p.N:ℝ)+Real.exp (-c*K p))+24/(p.N:ℝ) := add_le_add herr hgap
    _ ≤ (C+24)*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
      calc
        _ = (C+24)*(1/(p.N:ℝ)+Real.exp (-c*K p))-24*Real.exp (-c*K p) := by ring
        _ ≤ _ := sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalGreenBarrierComparison
