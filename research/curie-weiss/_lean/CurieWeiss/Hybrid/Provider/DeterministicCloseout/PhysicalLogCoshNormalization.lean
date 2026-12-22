module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalLogCoshNormalization
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∃ C : ℝ, 0 < C ∧ ∀ δ s : ℝ,
  0 < δ → δ ≤ 1/100 → s ∈ Ioo (0:ℝ) 1 → Real.artanh s = (1+δ)*s →
  Real.log (Real.cosh ((1+δ)*s)) = -(1/2:ℝ)*Real.log (1-s^2) ∧
  |Real.log (Real.cosh ((1+δ)*s)) - (3/2:ℝ)*δ| ≤ C*δ^2 := by
  obtain ⟨C,hC,hlog⟩ := CurieWeiss.Hybrid.physical_log_cosh_entropy_root_leading
  refine ⟨C,hC,?_⟩
  intro δ s hδ hδ0 hs hroot
  exact ⟨CurieWeiss.Hybrid.physical_log_cosh_entropy_root_identity δ s hs hroot,
    hlog δ s hδ hδ0 hs hroot⟩
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalLogCoshNormalization
