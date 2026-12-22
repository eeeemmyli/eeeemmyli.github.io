module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenQ24
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        |Real.log (GJ p i / GD p i) - (3 / 40 : ℝ) * L p| ≤
          C * (p.delta * L p + p.delta ^ 4 + 1 / K p) ∧
        p.delta ^ 4 / L p = 1 / ((p.N : ℝ) * p.delta) ∧
        1 / ((p.N : ℝ) * p.delta) = p.delta / K p := by
  exact CurieWeiss.Hybrid.hybrid_coarse_green_q24
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenQ24
