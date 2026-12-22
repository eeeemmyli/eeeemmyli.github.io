module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalARepresentation
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∀ p : Parameters,
  (∫ x in (0:ℝ)..s p, CurieWeiss.localTanh (beta p) x * (1-CurieWeiss.reducedSlope (beta p) x^2)) = Real.log (Real.cosh (beta p*s p))/beta p -
    CurieWeiss.phaseResidual (beta p) (s p) ∧
  |(∫ x in (0:ℝ)..s p, CurieWeiss.localTanh (beta p) x * (1-CurieWeiss.reducedSlope (beta p) x^2))| ≤ 1 := by
  intro p
  have hβ : 0<beta p := by dsimp only [beta];linarith only [p.delta_pos]
  have hs := (well_characterization p.delta p.delta_pos p.delta_le).1
  exact ⟨CurieWeiss.Hybrid.physical_A_integral_identity (beta p) (s p) hβ.ne' hs.1,
    CurieWeiss.Hybrid.physical_A_integral_abs_le_one (beta p) (s p) hβ.le hs.1⟩
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.PhysicalARepresentation
