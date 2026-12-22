module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual

open MeasureTheory Set

namespace CurieWeiss.Hybrid.Provider.AdjustedResidualIdentity
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
    ∀ (p : CurieWeiss.Physical.Parameters) (x : CurieWeiss.Physical.Coordinate),
    CurieWeiss.Physical.U p x = limitingPotential p x + finiteResidual p x / (p.N : ℝ) := by
  intro p x
  have hn : (p.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.N_pos)
  unfold CurieWeiss.Physical.U CurieWeiss.Hybrid.finiteResidual
    CurieWeiss.Physical.V CurieWeiss.Physical.H CurieWeiss.adjustedPotential
  field_simp [hn]
  ring

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.AdjustedResidualIdentity
