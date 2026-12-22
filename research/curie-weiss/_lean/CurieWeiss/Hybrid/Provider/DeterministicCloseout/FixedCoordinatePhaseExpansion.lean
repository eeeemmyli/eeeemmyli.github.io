module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.FixedCoordinatePhaseExpansion
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
  ∃ C:ℝ,0<C ∧ ∀ (δ s:ℝ),0<δ → δ≤1/100 → s∈Ioo (0:ℝ) 1 →
      Real.artanh s=(1+δ)*s → ∀ u∈Icc (0:ℝ) 1,
      |CurieWeiss.thermodynamicSlope (1+δ) (s*u)+
        s^3*(u*(1-u^2)/3)+s^5*(u*(1-u^4)/5)|≤C*s^7 := by
  obtain ⟨C,hC,hphase⟩ := CurieWeiss.Hybrid.hybrid_fixed_coordinate_phase_expansion
  refine ⟨C,hC,?_⟩
  intro δ s hδ hδ0 hs hroot u hu
  have h := hphase δ s hδ hδ0 hs hroot u hu
  have hb : 0≤C*s^7 := mul_nonneg hC.le (pow_nonneg hs.1.le 7)
  have hh := mul_le_mul_of_nonneg_left hu.2 hb
  exact h.trans (by simpa only [mul_one] using hh)
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.FixedCoordinatePhaseExpansion
