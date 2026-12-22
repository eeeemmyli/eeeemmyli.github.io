-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalWellGeometry

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem physical_well_geometry :
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧ ∀ p : Parameters, K0 ≤ K p →
  (∃! r : ℝ, 0 < r ∧ r < 1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r = r) ∧
  ∀ r : ℝ, 0 < r → r < 1 → CurieWeiss.effectiveTanh p.N (beta p) r = r →
    Real.sqrt (2*p.delta) < r ∧ r < s p ∧
    deriv (CurieWeiss.exactPotential p.N (beta p)) r = 0 ∧
    0 < deriv (deriv (CurieWeiss.exactPotential p.N (beta p))) r ∧
    0 ≤ s p^2-r^2 ∧ s p^2-r^2 ≤ 6*(CurieWeiss.finiteQ p.N (beta p)) ∧
    0 ≤ s p-r ∧ s p-r ≤ C*(CurieWeiss.finiteQ p.N (beta p))/Real.sqrt p.delta ∧
    0 ≤ CurieWeiss.exactPotential p.N (beta p) (s p)-CurieWeiss.exactPotential p.N (beta p) (r) ∧
    CurieWeiss.exactPotential p.N (beta p) (s p)-CurieWeiss.exactPotential p.N (beta p) (r) ≤ 12*(CurieWeiss.finiteQ p.N (beta p))^2 ∧
    CurieWeiss.effectiveTanh p.N (beta p) (-r) = -r ∧
    CurieWeiss.exactPotential p.N (beta p) (-r) = CurieWeiss.exactPotential p.N (beta p) (r) ∧
    deriv (CurieWeiss.exactPotential p.N (beta p)) (-r) = 0 ∧
    0 < deriv (deriv (CurieWeiss.exactPotential p.N (beta p))) (-r) ∧
    (∀ x ∈ Icc (-1:ℝ) 1, CurieWeiss.exactPotential p.N (beta p) (r) ≤ CurieWeiss.exactPotential p.N (beta p) (x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalWellGeometry.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
