module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalBarrierComparison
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
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧ ∀ p : Parameters, K0 ≤ K p →
  (∃! r : ℝ, 0 < r ∧ r < 1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r = r) ∧
  ∀ r : ℝ, 0 < r → r < 1 → CurieWeiss.effectiveTanh p.N (beta p) r = r →
    |(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) - (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p) - Real.log (Real.cosh (beta p*s p)) + beta p*CurieWeiss.phaseResidual (beta p) (s p)| ≤ C/(p.N:ℝ) ∧
    |(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) - CurieWeiss.limitingBarrierDifference (beta p) (s p) - (CurieWeiss.finiteQ p.N (beta p))*(∫ x in (0:ℝ)..s p, CurieWeiss.localTanh (beta p) x * (1-CurieWeiss.reducedSlope (beta p) x^2))| ≤ C*(CurieWeiss.finiteQ p.N (beta p))^2 ∧
    |(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) - (3/40:ℝ)*p.delta^5 - (3/2:ℝ)*p.delta/(p.N:ℝ)| ≤
      C*(p.delta^6+p.delta^2/(p.N:ℝ)+1/(p.N:ℝ)^2) ∧
    |(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p)/((3/40:ℝ)*p.delta^5+(3/2:ℝ)*p.delta/(p.N:ℝ))-1| ≤
      C*(p.delta+1/((p.N:ℝ)*p.delta)) := by
  obtain ⟨C1,K1,hC1,_hK1,hK11,h1⟩ := CurieWeiss.Hybrid.physical_finite_well_exact_barrier_cancellation
  obtain ⟨C2,K2,hC2,_hK2,hK21,h2⟩ := CurieWeiss.Hybrid.physical_finite_well_qA_barrier
  obtain ⟨C3,K3,hC3,hK3,h3⟩ := CurieWeiss.Hybrid.physical_root_qualified_leading
  obtain ⟨C4,K4,hC4,hK4,h4⟩ := CurieWeiss.Hybrid.physical_actual_root_relative_error
  obtain ⟨Ku,hKu,hunique⟩ := CurieWeiss.Physical.finite_well_existsUnique
  let C := C1+C2+C3+C4
  let K0 := max Ku (max K1 (max K2 (max K3 K4)))
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,K0,hC, hKu.trans (le_max_left _ _),?_⟩
  intro p hp
  have hpu : Ku≤K p := (le_max_left _ _).trans hp
  have hpA : max K1 (max K2 (max K3 K4))≤K p := (le_max_right _ _).trans hp
  have hp1 : K1≤K p := (le_max_left _ _).trans hpA
  have hpB : max K2 (max K3 K4)≤K p := (le_max_right _ _).trans hpA
  have hp2 : K2≤K p := (le_max_left _ _).trans hpB
  have hpD : max K3 K4≤K p := (le_max_right _ _).trans hpB
  have hp3 : K3≤K p := (le_max_left _ _).trans hpD
  have hp4 : K4≤K p := (le_max_right _ _).trans hpD
  obtain ⟨u,hu,huq⟩ := hunique p hpu
  obtain ⟨r1,_,_,hr10,hr11,hroot1,_,_,_,herr1⟩ := h1 p hp1
  obtain ⟨r2,_,_,hr20,hr21,hr2,_,_,_,herr2⟩ := h2 p hp2
  have same := actual_root_eq p u
  have hun : ∃! r : ℝ, 0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r=r := by
    refine ⟨r1,⟨hr10,hr11,hroot1⟩,?_⟩
    intro r hr
    exact same huq r r1 hr.1 hr.2.1 hr.2.2 hr10 hr11 hroot1
  refine ⟨hun,?_⟩
  intro r hr0 hr1 hr
  have he1 : r1=r := same huq r1 r hr10 hr11 hroot1 hr0 hr1 hr
  have he2 : r2=r := same huq r2 r hr20 hr21 hr2 hr0 hr1 hr
  rw [he1] at herr1
  rw [he2] at herr2
  have hn : 0≤(p.N:ℝ) := (Nat.cast_pos.mpr p.N_pos).le
  have hd : 0≤p.delta := p.delta_pos.le
  have hc1 : C1≤C := by dsimp only [C]; linarith only [hC2,hC3,hC4]
  have hc2 : C2≤C := by dsimp only [C]; linarith only [hC1,hC3,hC4]
  have hc3 : C3≤C := by dsimp only [C]; linarith only [hC1,hC2,hC4]
  have hc4 : C4≤C := by dsimp only [C]; linarith only [hC1,hC2,hC3]
  refine ⟨herr1.trans (div_le_div_of_nonneg_right hc1 hn),
    herr2.trans (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)),
    ((h3 p hp3).2 r hr0 hr1 hr).trans ?_,
    ((h4 p hp4).2 r hr0 hr1 hr).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hc3 (by positivity)
  · exact mul_le_mul_of_nonneg_right hc4 (by positivity)

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalBarrierComparison
