-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Hybrid.Provider.AdjustedResidualIdentity

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

public theorem adjusted_eq_limiting_add_residual :
    ∀ (p : CurieWeiss.Physical.Parameters) (x : CurieWeiss.Physical.Coordinate),
    CurieWeiss.Physical.U p x = limitingPotential p x + finiteResidual p x / (p.N : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.AdjustedResidualIdentity.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid
-- FROZEN_ANCHOR_SUFFIX_END
