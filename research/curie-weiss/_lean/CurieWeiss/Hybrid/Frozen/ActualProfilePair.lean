-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Hybrid.Provider.ActualProfilePair

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

public theorem actual_profile_pair :
    ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
    ∀ (p : CurieWeiss.Physical.Parameters) (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      (∀ x : WellCoordinate p,
        |wellDiffusion p x.val - wellReference p x| ≤
          C / (p.N : ℝ) * (1 + ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 4) * Real.exp (-c * ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 2) ∧
        DifferentiableAt ℝ (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y - CurieWeiss.Physical.wellF p)))) x.val.val ∧
        DifferentiableAt ℝ (deriv (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y - CurieWeiss.Physical.wellF p))))) x.val.val ∧
        CurieWeiss.Physical.w p ^ 2 * |deriv (deriv (fun y : ℝ => (Real.sqrt (1 - y ^ 2))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y - CurieWeiss.Physical.wellF p))))) x.val.val| ≤
          C * (1 + ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 2) * Real.exp (-c * ((x.val.val + CurieWeiss.Physical.s p) / CurieWeiss.Physical.w p) ^ 2)) ∧
      (∀ x : CurieWeiss.Physical.Coordinate, CurieWeiss.Physical.position p i.val ≤ x.val ∧ x.val ≤ 0 →
        |saddleDiffusion p x - saddleReference p x| ≤
          C / (p.N : ℝ) * (1 + (x.val / CurieWeiss.Physical.w p) ^ 4) * Real.exp (-c * (x.val / CurieWeiss.Physical.w p) ^ 2) ∧
        DifferentiableAt ℝ (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p * y) * Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y)) x.val ∧
        DifferentiableAt ℝ (deriv (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p * y) * Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y))) x.val ∧
        CurieWeiss.Physical.w p ^ 2 * |deriv (deriv (fun y : ℝ => Real.cosh (CurieWeiss.Physical.beta p * y) * Real.exp ((p.N : ℝ) * CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) y))) x.val| ≤
          C * (1 + (x.val / CurieWeiss.Physical.w p) ^ 2) * Real.exp (-c * (x.val / CurieWeiss.Physical.w p) ^ 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.ActualProfilePair.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid
-- FROZEN_ANCHOR_SUFFIX_END
