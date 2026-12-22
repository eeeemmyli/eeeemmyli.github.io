module

public import CurieWeiss.RootGeometry

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

theorem well_existsUnique (delta : ℝ) (hpos : 0 < delta) (hle : delta ≤ 1 / 100) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ Real.artanh t = (1 + delta) * t := by
  exact CurieWeiss.curieWeiss_root_existsUnique delta hpos hle

end
end
end CurieWeiss.Physical
