-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalARepresentation

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem physical_A_representation :
  ∀ p : Parameters,
  (∫ x in (0:ℝ)..s p, CurieWeiss.localTanh (beta p) x * (1-CurieWeiss.reducedSlope (beta p) x^2)) = Real.log (Real.cosh (beta p*s p))/beta p -
    CurieWeiss.phaseResidual (beta p) (s p) ∧
  |(∫ x in (0:ℝ)..s p, CurieWeiss.localTanh (beta p) x * (1-CurieWeiss.reducedSlope (beta p) x^2))| ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalARepresentation.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
