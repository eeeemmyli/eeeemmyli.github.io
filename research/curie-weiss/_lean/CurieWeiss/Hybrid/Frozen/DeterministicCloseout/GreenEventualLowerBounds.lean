-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenEventualLowerBounds

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem green_eventual_lower_bounds :
  ∀ (p : ℕ → Parameters) (i : ∀ n, Initial (p n)),
  Tendsto (fun n => (p n).delta) atTop (𝓝 (0 : ℝ)) →
  Tendsto (fun n => K (p n)) atTop atTop →
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop,
      -ε ≤ Real.log (GJ (p n) (i n) / GD (p n) (i n)) ∧
      1 - ε ≤ GJ (p n) (i n) / GD (p n) (i n) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenEventualLowerBounds.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
