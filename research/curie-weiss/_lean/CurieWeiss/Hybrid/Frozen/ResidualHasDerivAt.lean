-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Hybrid.Provider.ResidualHasDerivAt

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

public theorem residual_hasDerivAt :
    ∀ (p : CurieWeiss.Physical.Parameters) (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 →
    HasDerivAt
      (fun y : ℝ => (p.N : ℝ) *
        (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) y -
          ∫ r in (0 : ℝ)..y, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r) -
        Real.log (Real.cosh (CurieWeiss.Physical.beta p * y)))
      (-(CurieWeiss.Physical.beta p) * CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
          CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2 +
        CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
          (1 - CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2) *
          ((p.N : ℝ) * CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) /
            (1 + CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) *
              CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
              CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x) -
            CurieWeiss.Physical.beta p)) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.ResidualHasDerivAt.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid
-- FROZEN_ANCHOR_SUFFIX_END
