module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.WellCoordinate

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

def wellReference (p : CurieWeiss.Physical.Parameters)
    (x : WellCoordinate p) : ℝ :=
  (Real.sqrt (1 - x.val.val ^ 2))⁻¹ *
    Real.exp (-((p.N : ℝ) *
      (CurieWeiss.Physical.F p x.val - CurieWeiss.Physical.wellF p)))

end
end
end CurieWeiss.Hybrid
