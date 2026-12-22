module

public import CurieWeiss.Canonical.LocalizationScales
public import CurieWeiss.IntegratedPhase
public import CurieWeiss.Hybrid.Definitions.FiniteResidual
public import CurieWeiss.Hybrid.ResidualCalculus

open MeasureTheory Set

namespace CurieWeiss.Hybrid.Provider.ResidualHasDerivAt
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
public theorem result :
    ∀ (p : CurieWeiss.Physical.Parameters) (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 →
    HasDerivAt
      (fun y : ℝ => (p.N : ℝ) *
        (CurieWeiss.exactPotential p.N (CurieWeiss.Physical.beta p) y -
          ∫ r in (0 : ℝ)..y, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) r) -
        Real.log (Real.cosh (CurieWeiss.Physical.beta p * y)))
      (-(CurieWeiss.Physical.beta p) * CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
          CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2 +
        CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
          (1 - CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x ^ 2) *
          ((p.N : ℝ) * CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) /
            (1 + CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) *
              CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
              CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x) -
            CurieWeiss.Physical.beta p)) x := by
  intro p x hx
  have hV := CurieWeiss.hasDerivAt_exactPotential p.N (CurieWeiss.Physical.beta p)
    x p.N_pos hx
  have hL := CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope (CurieWeiss.Physical.beta p) x hx
  have hH := CurieWeiss.hasDerivAt_log_cosh (CurieWeiss.Physical.beta p) x
  have hd := ((hV.sub hL).const_mul (p.N : ℝ)).sub hH
  convert hd using 1
  rw [CurieWeiss.exact_potential_slope_mobius p.N
    (CurieWeiss.Physical.beta p) x p.N_pos hx.1.le hx.2.le]
  have hz := CurieWeiss.reduced_denominator_pos p.N
    (CurieWeiss.Physical.beta p) x p.N_pos hx.1.le hx.2.le
  have hz' : 0 < 1 + CurieWeiss.localTanh (CurieWeiss.Physical.beta p) x *
      CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) x *
      CurieWeiss.finiteQ p.N (CurieWeiss.Physical.beta p) := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hz
  field_simp [hz.ne', hz'.ne']
  ring

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.ResidualHasDerivAt
