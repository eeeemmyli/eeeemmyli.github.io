-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.BarrierInWellCoordinate

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem barrier_in_well_coordinate :
  ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s →
      |CurieWeiss.limitingBarrierDifference (1+δ) s-s^10/3240-s^12/1350|≤C*s^14 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.BarrierInWellCoordinate.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
