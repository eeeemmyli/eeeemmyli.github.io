-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.QuarticPathExample

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem quartic_path_example :
  (∃ p : ℕ → Parameters,
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop ∧
    ∀ n, (p n).delta = Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) ∧
  ∀ (p : ℕ → Parameters) (i : ∀ n, Initial (p n)),
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop →
    (∀ n, (p n).delta = Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) →
    (∀ᶠ n in atTop, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      CurieWeiss.effectiveTanh (p n).N (beta (p n)) r = r) ∧
    ∀ r : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < r n ∧ r n < 1 ∧
        CurieWeiss.effectiveTanh (p n).N (beta (p n)) (r n) = r n) →
      Tendsto (fun n =>
        (CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n)) /
          (p n).delta^5) atTop (𝓝 (63/40:ℝ)) ∧
      Tendsto (fun n => GJ (p n) (i n)/GD (p n) (i n)) atTop (𝓝 (1:ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.QuarticPathExample.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
