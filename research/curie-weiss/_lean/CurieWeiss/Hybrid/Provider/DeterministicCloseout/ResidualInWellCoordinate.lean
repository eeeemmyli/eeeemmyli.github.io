module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.ResidualInWellCoordinate
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN

public theorem result :
  ∃ C : ℝ, 0 < C ∧ ∀ δ s : ℝ,
  0 < δ → δ ≤ 1/100 → s ∈ Ioo (0:ℝ) 1 → Real.artanh s = (1+δ)*s →
  |CurieWeiss.phaseResidual (1+δ) s - s^8/216| ≤ C*s^10 := by
  obtain ⟨C,hC,hB⟩ := CurieWeiss.Hybrid.hybrid_phase_residual_uniform_leading
  refine ⟨C+5,by linarith only [hC],?_⟩
  intro δ s hδ hδ0 hs hroot
  obtain ⟨hl,hu⟩ := CurieWeiss.curieWeiss_root_bounds δ s hδ hs hroot
  have hv0 : 0≤3*δ-s^2 := sub_nonneg.mpr hu
  have hv : 3*δ-s^2≤9*δ^2 := by
    have hh := (div_le_iff₀ (by linarith only [hδ] : 0<1+3*δ)).mp hl
    nlinarith only [hh,mul_nonneg (show 0≤3*δ by positivity) hv0]
  have hdS : δ≤s^2 := by
    have hh := (div_le_iff₀ (by linarith only [hδ] : 0<1+3*δ)).mp hl
    have hm := mul_le_mul_of_nonneg_left hu (show 0≤3*δ by positivity)
    have hp := mul_nonneg hδ.le (show 0≤2-9*δ by linarith only [hδ0])
    nlinarith only [hh,hm,hp]
  have h4 : s^4≤9*δ^2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg s) hu 2
    nlinarith only [hh]
  have h6 : s^6≤27*δ^3 := by
    have hh := pow_le_pow_left₀ (sq_nonneg s) hu 3
    nlinarith only [hh]
  have hsum : s^6+3*δ*s^4+9*δ^2*s^2+27*δ^3≤108*δ^3 := by
    have h1:=mul_le_mul_of_nonneg_left h4 (show 0≤3*δ by positivity)
    have h2:=mul_le_mul_of_nonneg_left hu (show 0≤9*δ^2 by positivity)
    nlinarith only [h6,h1,h2]
  have hm := mul_le_mul hv hsum (show 0≤s^6+3*δ*s^4+9*δ^2*s^2+27*δ^3 by positivity)
    (show 0≤9*δ^2 by positivity)
  have hfac : (3*δ-s^2)*(s^6+3*δ*s^4+9*δ^2*s^2+27*δ^3)=81*δ^4-s^8 := by ring
  rw [hfac] at hm
  have hlow : 0≤(3*δ-s^2)*(s^6+3*δ*s^4+9*δ^2*s^2+27*δ^3) :=
    mul_nonneg hv0 (by positivity)
  rw [hfac] at hlow
  have hpoly : |(3/8:ℝ)*δ^4-s^8/216|≤5*δ^5 := by
    rw [abs_of_nonneg (by nlinarith only [hlow])]
    nlinarith only [hm,pow_nonneg hδ.le 5]
  have hpow : δ^5≤s^10 := by
    have hh:=pow_le_pow_left₀ hδ.le hdS 5
    nlinarith only [hh]
  calc
    _ ≤ |CurieWeiss.phaseResidual (1+δ) s-(3/8:ℝ)*δ^4|+
        |(3/8:ℝ)*δ^4-s^8/216| := abs_sub_le _ _ _
    _ ≤ C*δ^5+5*δ^5 := add_le_add (hB δ s hδ hδ0 hs hroot) hpoly
    _ = (C+5)*δ^5 := by ring
    _ ≤ (C+5)*s^10 := mul_le_mul_of_nonneg_left hpow (by linarith only [hC])
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.ResidualInWellCoordinate
