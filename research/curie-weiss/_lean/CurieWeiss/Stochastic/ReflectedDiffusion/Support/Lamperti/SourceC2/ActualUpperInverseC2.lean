module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.UpperAffineSpliceC2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.UpperInverseJets
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.UpperInverseAffine
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GreenBackward.CommonCollar

/-! Actual auxiliary inverse test C2 on an upper-unbounded domain, with the
SAME raw lower padding. It equals the ORIGINAL projected inverse on [-1,infty).
This makes no global C2 assertion at the lower projection kink. -/
set_option autoImplicit false
open Set MeasureTheory CurieWeiss.Physical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
open CurieWeiss.Stochastic.ReflectedDiffusionResearch.GreenBackward
noncomputable section

private theorem actual_upper_inverse_C2_bridge (p : Parameters) :
    ∃ (a b : ℝ) (ha : a < -1) (hb : 0 < b)
      (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
      (ρ : ℝ),0<ρ ∧
      Continuous (upperAffineSplice (cappedRawInverse p a b ha hb hnoise) (lampertiChart p 0) 0
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ)))) ∧
      ContDiffOn ℝ 2 (upperAffineSplice (cappedRawInverse p a b ha hb hnoise) (lampertiChart p 0) 0
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ)))) (Ioi (-1-ρ)) ∧
      ∀ y∈Ici (-1:ℝ),upperAffineSplice (cappedRawInverse p a b ha hb hnoise) (lampertiChart p 0) 0
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))) y=inverseChart p y := by
  classical
  obtain ⟨a,b,ha,hb,hnoise,ρ,hρ,hdom,hg,hGreen,hGc,hsource⟩ := actual_source_joint_test_collar p
  obtain ⟨h0,h1,h2⟩ := cappedRawInverse_upper_jets p a b ha hb hnoise
  refine ⟨a,b,ha,hb,hnoise,ρ,hρ,?_,?_,?_⟩
  · unfold upperAffineSplice
    apply continuous_if
    · intro y hy
      have he : y=lampertiChart p 0 := mem_singleton_iff.mp
        (frontier_Iic_subset (lampertiChart p 0) hy)
      subst y
      rw [h0]
      ring
    · exact (cappedRawInverse_continuous p a b ha hb hnoise).continuousOn
    · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  · apply upperAffineSplice_contDiffOn_two
      (cappedRawInverse p a b ha hb hnoise) (-1-ρ) (lampertiChart p 0+ρ) (lampertiChart p 0) 0
      (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ)))
    · linarith [(paper_transformed_target_above_lower p)]
    · linarith
    · intro y hy
      exact (hg y ⟨hy.1.le,hy.2.le⟩).contDiffWithinAt
    · exact h0
    · exact h1.deriv
    · exact h2.deriv
  · intro y hy
    by_cases hyc : y≤lampertiChart p 0
    · simp only [upperAffineSplice,if_pos hyc]
      exact hsource y ⟨hy,hyc⟩
    · simp only [upperAffineSplice,if_neg hyc,zero_add]
      exact (inverseChart_upper_affine p y (lt_of_not_ge hyc).le).symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
