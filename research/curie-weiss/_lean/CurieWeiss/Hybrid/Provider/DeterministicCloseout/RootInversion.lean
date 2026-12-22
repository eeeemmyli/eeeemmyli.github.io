module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.RootInversion
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s →
      |s^2-3*δ+(27/5:ℝ)*δ^2|≤C*δ^3 := by
  exact CurieWeiss.Hybrid.hybrid_uniform_root_inversion
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.RootInversion
