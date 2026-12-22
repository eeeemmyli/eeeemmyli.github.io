module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                              
                                                                           
                                                                                 
private theorem generic_continuous_stopped_evaluation_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (Y : Ω → ContinuousPath) (hYN : ∀ t,Measurable[F t] (fun ω => Y ω t))
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) (t : ℝ≥0) :
    Measurable[F t] (fun ω : Ω => Y ω (boundedClock (θ ω) t)) := by
  have hAdapt : StronglyAdapted F (fun r : ℝ≥0 => fun ω : Ω => Y ω r) :=
    fun r => (hYN r).stronglyMeasurable
  have hProg : IsStronglyProgressive F (fun r : ℝ≥0 => fun ω : Ω => Y ω r) :=
    hAdapt.isStronglyProgressive_of_continuous (fun ω => (Y ω).continuous)
  have hStop : StronglyMeasurable[F t]
      (stoppedValue (fun r : ℝ≥0 => fun ω : Ω => Y ω r)
        (fun ω => min (θ ω) (t:ℝ≥0∞))) :=
    stronglyMeasurable_stoppedValue_of_le hProg (hθ.min_const t) (fun _ => min_le_right _ _)
  convert hStop.measurable using 1
  funext ω
  dsimp only [stoppedValue,boundedClock]
  congr 1
  have hf : min (θ ω) (t:ℝ≥0∞)≠∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have hc : (min (θ ω) (t:ℝ≥0∞)).toNNReal=(min (θ ω) (t:ℝ≥0∞)).untopA := by
    rw [←ENNReal.coe_toNNReal hf]
    rw [ENNReal.toNNReal_coe]
    exact ((WithTop.untopA_eq_untop
      (WithTop.coe_ne_top : (((min (θ ω) (t:ℝ≥0∞)).toNNReal):WithTop ℝ≥0)≠⊤)).trans
      (WithTop.untop_coe ((min (θ ω) (t:ℝ≥0∞)).toNNReal))).symm
  change (min (t:ℝ≥0∞) (θ ω)).toNNReal=(min (θ ω) (t:ℝ≥0∞)).untopA
  rw [min_comm (t:ℝ≥0∞) (θ ω)]
  exact hc

private theorem generic_stopped_source_random_clock_raw_adaptation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) :
    ∀ t : ℝ≥0,
      Measurable[F t] (fun ω : Ω => X ω (boundedClock (θ ω) t)) ∧
      Measurable[F t] (fun ω : Ω => R ω (boundedClock (θ ω) t)) ∧
      Measurable[F t] (fun ω : Ω => I ω (boundedClock (θ ω) t)) := by
  intro t
  exact ⟨generic_continuous_stopped_evaluation_measurable F X hSol.adaptedX θ hθ t,
    generic_continuous_stopped_evaluation_measurable F R hSol.adaptedR θ hθ t,
    generic_continuous_stopped_evaluation_measurable F I hSol.adaptedI θ hθ t⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
