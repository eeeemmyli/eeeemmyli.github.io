module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenQ25
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      (∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        |Real.log (GJ p i / GD p i) / L p - (3 / 40 : ℝ)| ≤
          C * (p.delta + p.delta ^ 4 / L p + 1 / (K p * L p))) ∧
      ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ, Initial (p n)),
        Tendsto (fun n => (p n).delta) atTop (𝓝 (0 : ℝ)) →
        Tendsto (fun n => K (p n)) atTop atTop →
          (Tendsto (fun n => L (p n)) atTop (𝓝 (0 : ℝ)) →
            Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n))) atTop (𝓝 (0 : ℝ)) ∧
            Tendsto (fun n => GJ (p n) (i n) / GD (p n) (i n)) atTop (𝓝 (1 : ℝ))) ∧
          (∀ ell : ℝ, 0 < ell →
            Tendsto (fun n => L (p n)) atTop (𝓝 ell) →
              Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n))) atTop
                (𝓝 ((3 / 40 : ℝ) * ell)) ∧
              Tendsto (fun n => GJ (p n) (i n) / GD (p n) (i n)) atTop
                (𝓝 (Real.exp ((3 / 40 : ℝ) * ell)))) ∧
          (Tendsto (fun n => L (p n)) atTop atTop →
            Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n)) / L (p n)) atTop
              (𝓝 (3 / 40 : ℝ)) ∧
            Tendsto (fun n => Real.log (GJ (p n) (i n) / GD (p n) (i n))) atTop atTop ∧
            Tendsto (fun n => GJ (p n) (i n) / GD (p n) (i n)) atTop atTop) := by
  exact CurieWeiss.Hybrid.hybrid_coarse_green_q25
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.GreenQ25
