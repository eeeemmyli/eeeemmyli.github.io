module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.UniformScalarExpansions
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∃ C : ℝ, 0 < C ∧ ∀ δ s : ℝ,
  0 < δ → δ ≤ 1/100 → s ∈ Ioo (0:ℝ) 1 → Real.artanh s = (1+δ)*s →
  |CurieWeiss.limitingBarrierDifference (1+δ) s - (3/40:ℝ)*δ^5 +
    (27/200:ℝ)*δ^6| ≤ C*δ^7 ∧
  |CurieWeiss.phaseResidual (1+δ) s - (3/8:ℝ)*δ^4| ≤ C*δ^5 := by
  obtain ⟨Cd,hCd,hD⟩ := CurieWeiss.Hybrid.hybrid_limiting_barrier_delta_two_terms
  obtain ⟨Cb,hCb,hB⟩ := CurieWeiss.Hybrid.hybrid_phase_residual_uniform_leading
  refine ⟨Cd+Cb,by positivity,?_⟩
  intro δ s hδ hδ0 hs hroot
  constructor
  · exact (hD δ s hδ hδ0 hs hroot).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCb.le) (pow_nonneg hδ.le 7))
  · exact (hB δ s hδ hδ0 hs hroot).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCd.le) (pow_nonneg hδ.le 5))
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.UniformScalarExpansions
