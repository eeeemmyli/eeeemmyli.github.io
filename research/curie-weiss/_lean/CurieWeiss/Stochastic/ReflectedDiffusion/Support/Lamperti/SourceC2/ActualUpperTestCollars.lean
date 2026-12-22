module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.UpperSourceCoefficients

/-! Produced compact collars for every actual upper stopping target. The
chosen HALF radius makes the closed lower endpoint strictly interior to the
proved open C2 domain; no assertion at that domain's lower endpoint is made. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private theorem actual_upper_test_compact_collars (p : Parameters) :
    ∃ (a b : ℝ) (ha : a < -1) (hb : 0 < b)
      (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
      (η : ℝ),0<η ∧ Continuous (upperSourceInverse p a b ha hb hnoise) ∧
      (∀ M : ℝ,∀ z∈Icc (-1-η) (M+η),ContDiffAt ℝ 2 (upperSourceInverse p a b ha hb hnoise) z) ∧
      ∀ z∈Ici (-1:ℝ),upperSourceInverse p a b ha hb hnoise z=inverseChart p z := by
  obtain ⟨a,b,ha,hb,hnoise,ρ,hρ,hCont,hC2,hAgree⟩ := actual_upper_inverse_C2_bridge p
  refine ⟨a,b,ha,hb,hnoise,ρ/2,by positivity,hCont,?_,hAgree⟩
  intro M z hz
  apply hC2.contDiffAt
  apply isOpen_Ioi.mem_nhds
  show -1-ρ<z
  linarith [hz.1]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
