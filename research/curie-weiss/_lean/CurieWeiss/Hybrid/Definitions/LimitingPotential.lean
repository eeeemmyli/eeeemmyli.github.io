module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

def limitingPotential (p : CurieWeiss.Physical.Parameters)
    (x : CurieWeiss.Physical.Coordinate) : ℝ :=
  ∫ y in (0 : ℝ)..x.val, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y

end
end
end CurieWeiss.Hybrid
