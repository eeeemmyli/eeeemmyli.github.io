-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenQ24

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem green_q24 :
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        |Real.log (GJ p i / GD p i) - (3 / 40 : ℝ) * L p| ≤
          C * (p.delta * L p + p.delta ^ 4 + 1 / K p) ∧
        p.delta ^ 4 / L p = 1 / ((p.N : ℝ) * p.delta) ∧
        1 / ((p.N : ℝ) * p.delta) = p.delta / K p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenQ24.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
