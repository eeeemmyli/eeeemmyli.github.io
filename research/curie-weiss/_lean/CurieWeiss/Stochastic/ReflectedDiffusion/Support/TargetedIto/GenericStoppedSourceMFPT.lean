module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedSourceCrossSpaceLawUniqueness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.PaperPhysicalModelBridge
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualFilteredBrownian
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization GenericCells
noncomputable section

                                                                            
                                                                           
                                                                            
private theorem source_firstZeroHit_functional_measurable :
    Measurable (firstZeroHit : ContinuousPath → ℝ≥0∞) :=
  generic_firstZeroHit_measurable actualBrownianNatural (fun w : ContinuousPath => w)
    actual_filtered_brownian.adapted

                                                                            
                                                                                
                                                                           
private theorem generic_stopped_source_first_hit_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)
      μ F W X R I) :
    μ.map (fun ω : Ω => firstZeroHit (X ω))=pathLaw.map (paperEqualityHit p i) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  obtain ⟨Rc,Ic,hPaper⟩ := paperStoppedPhysical_genuine_source_solution p i
  have hLaw : μ.map X=pathLaw.map (paperStoppedPhysicalMap p i) :=
    generic_stopped_source_cross_space_law_unique_exact_type p
      (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ pathLaw F actualBrownianNatural
      W X R I (fun w : ContinuousPath => w) (paperStoppedPhysicalMap p i) Rc Ic
      hW actual_filtered_brownian hSol hPaper
  calc
    _ = (μ.map X).map firstZeroHit :=
      (Measure.map_map source_firstZeroHit_functional_measurable hSol.measurableX).symm
    _ = (pathLaw.map (paperStoppedPhysicalMap p i)).map firstZeroHit := by rw [hLaw]
    _ = pathLaw.map (fun w : ContinuousPath => firstZeroHit (paperStoppedPhysicalMap p i w)) :=
      Measure.map_map source_firstZeroHit_functional_measurable hPaper.measurableX
    _ = pathLaw.map (paperEqualityHit p i) := by
      congr 1
      exact funext (paperStoppedPhysical_firstZeroHit p i)

                                                                            
                                                                             
                                                                             
private theorem generic_stopped_source_actual_first_hit_MFPT
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)
      μ F W X R I) :
    Measurable (fun ω : Ω => firstZeroHit (X ω)) ∧
    (∀ᵐ ω : Ω ∂μ,firstZeroHit (X ω)≠∞) ∧
    Integrable (fun ω : Ω => (firstZeroHit (X ω)).toReal) μ ∧
    (∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ)=GD p i := by
  let τ (ω : Ω) := firstZeroHit (X ω)
  have hτ : Measurable τ := generic_firstZeroHit_measurable F X hSol.adaptedX
  have hτLaw := generic_stopped_source_first_hit_law μ F W hW p i X R I hSol
  have hCanonMeas : Measurable (paperEqualityHit p i) := paperEqualityHit_measurable p i
  -- Actual source ENNReal hit is finite AE first; no toReal reasoning used.
  have hCanonFinite : ∀ᵐ w : ContinuousPath ∂pathLaw,paperEqualityHit p i w≠∞ :=
    (paper_first_hit_integrable p i).2.1
  have hFiniteLaw : ∀ᵐ z : ℝ≥0∞ ∂pathLaw.map (paperEqualityHit p i),z≠∞ :=
    (ae_map_iff hCanonMeas.aemeasurable (measurableSet_singleton (∞:ℝ≥0∞)).compl).2 hCanonFinite
  have hSourceFiniteLaw : ∀ᵐ z : ℝ≥0∞ ∂μ.map τ,z≠∞ := by
    rw [hτLaw]
    exact hFiniteLaw
  have hFinite : ∀ᵐ ω : Ω ∂μ,τ ω≠∞ := ae_of_ae_map hτ.aemeasurable hSourceFiniteLaw
  -- It is now legitimate to transfer the real-valued finite hitting clock.
  have hReal : Measurable (ENNReal.toReal : ℝ≥0∞ → ℝ) := measurable_id.ennreal_toReal
  have hCanonInt : Integrable (fun w : ContinuousPath => (paperEqualityHit p i w).toReal) pathLaw :=
    (paper_first_hit_integrable p i).2.2.1
  have hClockLawInt : Integrable ENNReal.toReal (pathLaw.map (paperEqualityHit p i)) :=
    (integrable_map_measure hReal.aestronglyMeasurable hCanonMeas.aemeasurable).2 hCanonInt
  have hSourceClockLawInt : Integrable ENNReal.toReal (μ.map τ) := by
    rw [hτLaw]
    exact hClockLawInt
  refine ⟨hτ,hFinite,?_,?_⟩
  · exact (integrable_map_measure hReal.aestronglyMeasurable hτ.aemeasurable).1 hSourceClockLawInt
  · calc
      _ = ∫ z : ℝ≥0∞,z.toReal ∂μ.map τ :=
        (integral_map hτ.aemeasurable hReal.aestronglyMeasurable).symm
      _ = ∫ z : ℝ≥0∞,z.toReal ∂pathLaw.map (paperEqualityHit p i) := by rw [hτLaw]
      _ = ∫ w : ContinuousPath,(paperEqualityHit p i w).toReal ∂pathLaw :=
        integral_map hCanonMeas.aemeasurable hReal.aestronglyMeasurable
      _ = GD p i := paper_first_hit_mean_eq_GD p i

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
