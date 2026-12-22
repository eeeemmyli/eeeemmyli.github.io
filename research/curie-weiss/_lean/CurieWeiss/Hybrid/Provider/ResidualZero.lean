module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual

open MeasureTheory Set

namespace CurieWeiss.Hybrid.Provider.ResidualZero
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
    ∀ p : CurieWeiss.Physical.Parameters,
    finiteResidual p ⟨0, by constructor <;> norm_num⟩ = 0 := by
  intro p
  simp [CurieWeiss.Hybrid.finiteResidual, CurieWeiss.Hybrid.limitingPotential,
    CurieWeiss.Physical.V, CurieWeiss.Physical.H, CurieWeiss.exactPotential_zero]

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.ResidualZero
