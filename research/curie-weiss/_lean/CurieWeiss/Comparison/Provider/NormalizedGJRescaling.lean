module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Canonical.Pilot.Normalization

open Set Filter
open scoped Topology

namespace CurieWeiss.Comparison.Provider.NormalizedGJRescaling
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
open CurieWeiss.Physical

theorem result :
    ∀ (p : Parameters) (i : Initial p),
      GJ p i = CurieWeiss.jumpGreen p.N (b p) i.val.val (beta p) := by
  intro p i
  rw [CurieWeiss.jumpGreen_exact_sum]
  unfold GJ
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  calc
    _ = (Cnormal p / h p * (h p / Cnormal p)) *
        (CurieWeiss.edgeResistance p.N k (beta p) *
          ∑ j ∈ Finset.range (k + 1), CurieWeiss.stateWeight p.N j (beta p)) := by
      ring
    _ = _ := by rw [normalization_mul_cancel, one_mul]
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Comparison.Provider.NormalizedGJRescaling
