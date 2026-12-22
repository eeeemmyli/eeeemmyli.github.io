module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

def saddleReference (p : CurieWeiss.Physical.Parameters)
    (x : CurieWeiss.Physical.Coordinate) : ℝ :=
  CurieWeiss.Physical.H p x * Real.exp ((p.N : ℝ) * CurieWeiss.Physical.F p x)

end
end
end CurieWeiss.Hybrid
