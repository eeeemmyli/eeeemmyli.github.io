module

public import CurieWeiss.Canonical.WellCharacterization

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

theorem well_eq_positiveWell (delta : ℝ) (hpos : 0 < delta) (hle : delta ≤ 1 / 100) :
    well delta hpos hle = CurieWeiss.positiveWell delta := by
  exact ((well_characterization delta hpos hle).2 (CurieWeiss.positiveWell delta)
    (CurieWeiss.positiveWell_spec delta hpos hle)).symm

end
end
end CurieWeiss.Physical
