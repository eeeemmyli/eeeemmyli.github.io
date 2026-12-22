module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalBarrierCrossover
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∀ (p : ℕ → Parameters),
  Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)) →
  Tendsto (fun n => K (p n)) atTop atTop →
  (∀ᶠ n in atTop,∃ r:ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh (p n).N (1+(p n).delta) r=r) ∧
    ∀ r:ℕ→ℝ,
      (∀ᶠ n in atTop,0<r n ∧ r n<1 ∧
        CurieWeiss.effectiveTanh (p n).N (1+(p n).delta) (r n)=r n) →
      (Tendsto (fun n=>((p n).N:ℝ)*(p n).delta^4) atTop atTop →
        Tendsto (fun n=>(CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/
          (p n).delta^5) atTop (𝓝 (3/40:ℝ))) ∧
      (∀ m0:ℝ,0<m0 → Tendsto (fun n=>((p n).N:ℝ)*(p n).delta^4) atTop (𝓝 m0) →
        Tendsto (fun n=>(CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/
          (p n).delta^5) atTop (𝓝 ((3/40:ℝ)+(3/2:ℝ)/m0))) ∧
      (Tendsto (fun n=>((p n).N:ℝ)*(p n).delta^4) atTop (𝓝 (0:ℝ)) →
        Tendsto (fun n=>(CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/
          ((3/2:ℝ)*(p n).delta/((p n).N:ℝ))) atTop (𝓝 (1:ℝ))) := by
  exact CurieWeiss.Hybrid.physical_actual_root_M_regimes
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalBarrierCrossover
