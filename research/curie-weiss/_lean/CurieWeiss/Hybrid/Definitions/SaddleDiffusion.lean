module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

def saddleDiffusion (p : CurieWeiss.Physical.Parameters)
    (x : CurieWeiss.Physical.Coordinate) : ℝ :=
  Real.exp ((p.N : ℝ) * CurieWeiss.Physical.V p x)

end
end
end CurieWeiss.Hybrid
