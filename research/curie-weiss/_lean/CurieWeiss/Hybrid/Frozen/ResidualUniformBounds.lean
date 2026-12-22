-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Hybrid.Provider.ResidualUniformBounds

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

public theorem residual_uniform_bounds :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
    ∀ p : CurieWeiss.Physical.Parameters, K0 ≤ CurieWeiss.Physical.K p →
      (∀ x : CurieWeiss.Physical.Coordinate, |finiteResidual p x| ≤ C) ∧
      |finiteResidual p (CurieWeiss.Physical.wellCoordinate p) +
        CurieWeiss.Physical.beta p *
          CurieWeiss.phaseResidual (CurieWeiss.Physical.beta p) (CurieWeiss.Physical.s p)| ≤
        C / (p.N : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.ResidualUniformBounds.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid
-- FROZEN_ANCHOR_SUFFIX_END
