module

public import CurieWeiss.Canonical.Well

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

theorem well_characterization (delta : ℝ) (hpos : 0 < delta) (hle : delta ≤ 1 / 100) :
    (well delta hpos hle ∈ Ioo (0 : ℝ) 1 ∧
      Real.artanh (well delta hpos hle) = (1 + delta) * well delta hpos hle) ∧
    ∀ t : ℝ, (t ∈ Ioo (0 : ℝ) 1 ∧ Real.artanh t = (1 + delta) * t) →
      t = well delta hpos hle := by
  exact Classical.choose_spec (well_existsUnique delta hpos hle)

end
end
end CurieWeiss.Physical
