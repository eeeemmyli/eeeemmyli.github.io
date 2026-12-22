module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFirstZeroHit
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                            
                                                                        
                                                                               
private theorem generic_stopped_solution_post_hit_constancy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I) :
    ∀ᵐ ω : Ω ∂μ,∀ s t : ℝ≥0,s≤t → firstZeroHit (X ω)≤(s:ℝ≥0∞) →
      R ω s=R ω t ∧ I ω s=I ω t := by
  filter_upwards [hSol.absorbed,hSol.regulatorContact,hSol.equation] with ω hAbs hContact hEq
  intro s t hst hhit
  have hhitT : firstZeroHit (X ω)≤(t:ℝ≥0∞) :=
    hhit.trans (by exact_mod_cast hst)
  have hR : R ω s=R ω t := by
    apply hContact s t hst
    intro r hr
    have hhitR : firstZeroHit (X ω)≤(r:ℝ≥0∞) :=
      hhit.trans (by exact_mod_cast hr.1.le)
    rw [hAbs r hhitR]
    norm_num
  have hclock : boundedClock (firstZeroHit (X ω)) s=boundedClock (firstZeroHit (X ω)) t := by
    simp only [boundedClock,min_eq_right hhit,min_eq_right hhitT]
  have hs := hEq s
  have ht := hEq t
  rw [hAbs s hhit] at hs
  rw [hAbs t hhitT,←hclock,←hR] at ht
  exact ⟨hR,by linarith [hs,ht]⟩

private theorem generic_stopped_solution_finite_hit_post_hit_constancy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I) :
    ∀ᵐ ω : Ω ∂μ,firstZeroHit (X ω)≠∞ →
      ∃ q : ℝ≥0,firstZeroHit (X ω)=(q:ℝ≥0∞) ∧ X ω q=0 ∧
        ∀ t : ℝ≥0,q≤t → R ω q=R ω t ∧ I ω q=I ω t := by
  filter_upwards [generic_stopped_solution_post_hit_constancy μ F p v W X R I hSol] with ω hPost
  intro hfinite
  obtain ⟨q,hq,hXq,hfirst⟩ := generic_firstZeroHit_attained (X ω) hfinite
  refine ⟨q,hq,hXq,?_⟩
  intro t hqt
  exact hPost q t hqt hq.le

private theorem generic_stopped_solution_clock_invariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I) :
    ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
      R ω (boundedClock (firstZeroHit (X ω)) t)=R ω t ∧
      I ω (boundedClock (firstZeroHit (X ω)) t)=I ω t := by
  filter_upwards [generic_stopped_solution_post_hit_constancy μ F p v W X R I hSol] with ω hPost
  intro t
  by_cases hhit : firstZeroHit (X ω)≤(t:ℝ≥0∞)
  · have hfinite : firstZeroHit (X ω)≠∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hhit
    obtain ⟨q,hq,hXq,hfirst⟩ := generic_firstZeroHit_attained (X ω) hfinite
    have hqt : q≤t := by exact_mod_cast (hq ▸ hhit)
    have hqle : (q:ℝ≥0∞)≤(t:ℝ≥0∞) := by exact_mod_cast hqt
    have hclock : boundedClock (firstZeroHit (X ω)) t=q := by
      simp only [boundedClock,hq,min_eq_right hqle,ENNReal.toNNReal_coe]
    rw [hclock]
    exact hPost q t hqt hq.le
  · have ht : (t:ℝ≥0∞)≤firstZeroHit (X ω) := le_of_not_ge hhit
    have hclock : boundedClock (firstZeroHit (X ω)) t=t := by
      simp only [boundedClock,min_eq_left ht,ENNReal.toNNReal_coe]
    rw [hclock]
    exact ⟨rfl,rfl⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
