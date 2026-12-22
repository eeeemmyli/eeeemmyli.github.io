module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.LimitingPotential

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

def finiteResidual (p : CurieWeiss.Physical.Parameters)
    (x : CurieWeiss.Physical.Coordinate) : ℝ :=
  (p.N : ℝ) * (CurieWeiss.Physical.V p x - limitingPotential p x) -
    Real.log (CurieWeiss.Physical.H p x)

end
end
end CurieWeiss.Hybrid
