-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalLogCoshNormalization

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem physical_log_cosh_normalization :
  ∃ C : ℝ, 0 < C ∧ ∀ δ s : ℝ,
  0 < δ → δ ≤ 1/100 → s ∈ Ioo (0:ℝ) 1 → Real.artanh s = (1+δ)*s →
  Real.log (Real.cosh ((1+δ)*s)) = -(1/2:ℝ)*Real.log (1-s^2) ∧
  |Real.log (Real.cosh ((1+δ)*s)) - (3/2:ℝ)*δ| ≤ C*δ^2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalLogCoshNormalization.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
