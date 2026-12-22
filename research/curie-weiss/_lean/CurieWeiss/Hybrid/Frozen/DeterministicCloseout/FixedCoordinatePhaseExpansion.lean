-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.FixedCoordinatePhaseExpansion

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem fixed_coordinate_phase_expansion :
  ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s → ∀ u∈Icc (0:ℝ) 1,
      |CurieWeiss.thermodynamicSlope (1+δ) (s*u)+
        s^3*(u*(1-u^2)/3)+s^5*(u*(1-u^4)/5)|≤C*s^7 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.FixedCoordinatePhaseExpansion.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
