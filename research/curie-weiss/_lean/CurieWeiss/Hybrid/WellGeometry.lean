module

public import CurieWeiss.Hybrid.Definitions.WellCoordinate
public import CurieWeiss.Canonical.Pilot.NearestState

open MeasureTheory Set

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
theorem well_window_is_central (p : CurieWeiss.Physical.Parameters) (x : ℝ)
    (hx : |x + CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta / 3) : |x| < 1 / 2 := by
  have hs := CurieWeiss.Physical.s_lt_quarter p
  have hs0 := (CurieWeiss.Physical.s_mem_Ioo p).1
  have hr := Real.sqrt_nonneg p.delta
  have hr2 := Real.sq_sqrt p.delta_pos.le
  have hu : Real.sqrt p.delta ≤ 1 / 10 := by
    nlinarith only [hr, hr2, p.delta_le]
  have hh := abs_le.mp hx
  apply abs_lt.mpr
  constructor <;> linarith only [hh.1, hh.2, hs, hs0, hu]

theorem wellCoordinate_is_central (p : CurieWeiss.Physical.Parameters) (x : WellCoordinate p) :
    |x.val.val| < 1 / 2 :=
  well_window_is_central p x.val.val x.property

theorem well_window_is_physical (p : CurieWeiss.Physical.Parameters) (x : ℝ)
    (hx : |x + CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta / 3) :
    x ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_lt.mp (well_window_is_central p x hx)
  constructor <;> linarith only [h.1, h.2]

theorem wellCoordinate_source_iff (p : CurieWeiss.Physical.Parameters) (x : ℝ) :
    (∃ y : WellCoordinate p, y.val.val = x) ↔
      |x + CurieWeiss.Physical.s p| ≤ Real.sqrt p.delta / 3 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨⟨x, well_window_is_physical p x hx⟩, hx⟩, rfl⟩

theorem wellCoordinate_nonempty (p : CurieWeiss.Physical.Parameters) :
    Nonempty (WellCoordinate p) := by
  have hx : |-CurieWeiss.Physical.s p + CurieWeiss.Physical.s p| ≤
      Real.sqrt p.delta / 3 := by
    simpa only [neg_add_cancel, abs_zero] using
      div_nonneg (Real.sqrt_nonneg p.delta) (by norm_num : (0 : ℝ) ≤ 3)
  exact ⟨⟨⟨-CurieWeiss.Physical.s p,
    well_window_is_physical p (-CurieWeiss.Physical.s p) hx⟩, hx⟩⟩

-- IMPLEMENTATION_BODY_END
end
end
end CurieWeiss.Hybrid
