-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Hybrid.Provider.JointGreenComparison

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

public theorem hybrid_joint_green_comparison :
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
          C * (1 / (p.N : ℝ) + Real.exp (-c * CurieWeiss.Physical.K p)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.JointGreenComparison.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid
-- FROZEN_ANCHOR_SUFFIX_END
