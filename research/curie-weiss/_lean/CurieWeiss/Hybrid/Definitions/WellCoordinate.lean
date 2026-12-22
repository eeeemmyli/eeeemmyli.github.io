module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

abbrev WellCoordinate (p : CurieWeiss.Physical.Parameters) :=
  {x : CurieWeiss.Physical.Coordinate //
    |x.val + CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta / 3}

end
end
end CurieWeiss.Hybrid
