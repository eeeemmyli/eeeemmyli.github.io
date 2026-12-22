-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Comparison.Provider.NormalizedGJRescaling

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

public theorem normalized_GJ_rescaling :
    ∀ (p : Parameters) (i : Initial p),
  GJ p i = CurieWeiss.jumpGreen p.N (b p) i.val.val (beta p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Comparison.Provider.NormalizedGJRescaling.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Physical
-- FROZEN_ANCHOR_SUFFIX_END
