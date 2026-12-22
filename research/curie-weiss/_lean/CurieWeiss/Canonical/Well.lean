module

public import CurieWeiss.Canonical.WellExistsUnique

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

def well (delta : ℝ) (hpos : 0 < delta) (hle : delta ≤ 1 / 100) : ℝ :=
  Classical.choose (well_existsUnique delta hpos hle)

end
end
end CurieWeiss.Physical
