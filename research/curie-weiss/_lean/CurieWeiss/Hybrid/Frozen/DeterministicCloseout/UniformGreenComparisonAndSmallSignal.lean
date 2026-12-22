-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Provider.DeterministicCloseout.UniformGreenComparisonAndSmallSignal

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Deterministic
noncomputable section
@[expose] public section
open CurieWeiss.Physical

public theorem uniform_green_comparison_and_small_signal :
  ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
  (∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
    0 < GJ p i ∧ 0 < GD p i ∧
    |Real.log (GJ p i / GD p i) -
      (p.N : ℝ) * (wellU p - wellF p)| ≤
      C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ∧
    |Real.log (GJ p i / GD p i) -
      (p.N : ℝ) * CurieWeiss.limitingBarrierDifference (beta p) (s p) +
      beta p * CurieWeiss.phaseResidual (beta p) (s p)| ≤
      C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ∧
    |Real.log (GJ p i / GD p i) - (3 / 40 : ℝ) * L p +
      (27 / 200 : ℝ) * p.delta * L p + (3 / 8 : ℝ) * p.delta ^ 4| ≤
      C * (p.delta ^ 2 * L p + p.delta ^ 5 +
        1 / (p.N : ℝ) + Real.exp (-c * K p))) ∧
  (∀ δ s : ℝ, 0 < δ → δ ≤ 1 / 100 → s ∈ Ioo (0 : ℝ) 1 →
    Real.artanh s = (1 + δ) * s →
    |CurieWeiss.limitingBarrierDifference (1 + δ) s -
      (3 / 40 : ℝ) * δ ^ 5 + (27 / 200 : ℝ) * δ ^ 6| ≤ C * δ ^ 7 ∧
    |CurieWeiss.phaseResidual (1 + δ) s - (3 / 8 : ℝ) * δ ^ 4| ≤ C * δ ^ 5) ∧
  ∀ (p : ℕ → Parameters) (i : ∀ n, Initial (p n)),
    Tendsto (fun n => (p n).delta) atTop (𝓝 (0 : ℝ)) →
    Tendsto (fun n => K (p n)) atTop atTop →
    (Tendsto (fun n => (1 / ((p n).N : ℝ) + Real.exp (-c * K (p n))) /
        L (p n)) atTop (𝓝 (0 : ℝ)) →
      Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n)) /
          L (p n)) atTop (𝓝 (3 / 40 : ℝ)) ∧
      (Tendsto (fun n => L (p n)) atTop (𝓝 (0 : ℝ)) →
        Tendsto (fun n => (GJ (p n) (i n) / GD (p n) (i n) - 1) /
          L (p n)) atTop (𝓝 (3 / 40 : ℝ)))) ∧
    (Tendsto (fun n => K (p n) * L (p n)) atTop atTop →
      Tendsto (fun n => (1 / ((p n).N : ℝ) + Real.exp (-c * K (p n))) /
        L (p n)) atTop (𝓝 (0 : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact CurieWeiss.Hybrid.Provider.DeterministicCloseout.UniformGreenComparisonAndSmallSignal.result
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end
end CurieWeiss.Hybrid.Deterministic
-- FROZEN_ANCHOR_SUFFIX_END
