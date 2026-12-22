-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalBarrierComparison

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem physical_barrier_comparison :
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧ ∀ p : Parameters, K0 ≤ K p →
  (∃! r : ℝ, 0 < r ∧ r < 1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r = r) ∧
  ∀ r : ℝ, 0 < r → r < 1 → CurieWeiss.effectiveTanh p.N (beta p) r = r →
    |(p.N:ℝ)*(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) - (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p) - Real.log (Real.cosh (beta p*s p)) + beta p*CurieWeiss.phaseResidual (beta p) (s p)| ≤ C/(p.N:ℝ) ∧
    |(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) - CurieWeiss.limitingBarrierDifference (beta p) (s p) - (CurieWeiss.finiteQ p.N (beta p))*(∫ x in (0:ℝ)..s p, CurieWeiss.localTanh (beta p) x * (1-CurieWeiss.reducedSlope (beta p) x^2))| ≤ C*(CurieWeiss.finiteQ p.N (beta p))^2 ∧
    |(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p) - (3/40:ℝ)*p.delta^5 - (3/2:ℝ)*p.delta/(p.N:ℝ)| ≤
      C*(p.delta^6+p.delta^2/(p.N:ℝ)+1/(p.N:ℝ)^2) ∧
    |(CurieWeiss.exactPotential p.N (beta p) (r) - wellF p)/((3/40:ℝ)*p.delta^5+(3/2:ℝ)*p.delta/(p.N:ℝ))-1| ≤
      C*(p.delta+1/((p.N:ℝ)*p.delta)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalBarrierComparison.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
