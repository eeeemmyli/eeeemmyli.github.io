-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalGreenBarrierComparison

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem physical_green_barrier_comparison :
  ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
  ∀ p : Parameters, K0 ≤ K p →
  (∃! r : ℝ, 0 < r ∧ r < 1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r = r) ∧
  ∀ r : ℝ, 0 < r → r < 1 → CurieWeiss.effectiveTanh p.N (beta p) r = r →
  ∀ i : Initial p,
    0 < GJ p i ∧ 0 < GD p i ∧
    |Real.log (GJ p i/GD p i) - (p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) + Real.log (Real.cosh (beta p*s p))| ≤
      C*(1/(p.N:ℝ)+Real.exp (-c*K p)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalGreenBarrierComparison.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
