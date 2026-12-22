-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Hybrid.Provider.ResidualZero

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

public theorem residual_zero :
    ∀ p : CurieWeiss.Physical.Parameters,
    finiteResidual p ⟨0, by constructor <;> norm_num⟩ = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.ResidualZero.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid
-- FROZEN_ANCHOR_SUFFIX_END
