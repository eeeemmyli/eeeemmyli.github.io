module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.FilteredBrownianPathLaw
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Exact L2 pullback under the ACTUALLY derived Brownian pushforward law.
The convergence implication is conditional INTERNAL transport infrastructure;
its canonical convergence premise must be discharged by an actual producer.
It is not the source-solution existence theorem. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GaussianInstantiation.Realization
noncomputable section

private theorem filtered_brownian_eLpNorm_pullback
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (f : ContinuousPath → ℝ) (hf : Measurable f) :
    eLpNorm (fun ω : Ω => f (W ω)) 2 μ=eLpNorm f 2 pathLaw := by
  have hfm : AEStronglyMeasurable f (μ.map W) := by
    rw [filtered_brownian_path_law μ F W hW]
    exact hf.aestronglyMeasurable
  have he := eLpNorm_map_measure (p := (2:ℝ≥0∞)) hfm hW.measurable.aemeasurable
  rw [filtered_brownian_path_law μ F W hW] at he
  exact he.symm

private theorem filtered_brownian_L2_error_pullback
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (f g : ContinuousPath → ℝ) (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (fun ω : Ω => f (W ω)-g (W ω)) 2 μ=
      eLpNorm (fun w : ContinuousPath => f w-g w) 2 pathLaw :=
  filtered_brownian_eLpNorm_pullback μ F W hW (fun w => f w-g w) (hf.sub hg)

private theorem filtered_brownian_L2_limit_pullback
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (f : ℕ → ContinuousPath → ℝ) (g : ContinuousPath → ℝ)
    (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    (hlim : Tendsto (fun n : ℕ => eLpNorm (fun w : ContinuousPath => f n w-g w) 2 pathLaw)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω => f n (W ω)-g (W ω)) 2 μ) atTop (𝓝 0) := by
  have he (n : ℕ) := filtered_brownian_L2_error_pullback μ F W hW (f n) g (hf n) hg
  simpa only [he] using hlim

private theorem unstopped_source_sum_composition
    {Ω : Type*} (p : Parameters) (X : ContinuousPath → ContinuousPath)
    (W : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    unstoppedNoiseSum p (fun η : Ω => X (W η)) W T n ω=
      unstoppedNoiseSum p X (fun w : ContinuousPath => w) T n (W ω) := rfl

private theorem stopped_source_sum_composition
    {Ω : Type*} (p : Parameters) (X : ContinuousPath → ContinuousPath)
    (W : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    stoppedNoiseSum p (fun η : Ω => X (W η)) W T n ω=
      stoppedNoiseSum p X (fun w : ContinuousPath => w) T n (W ω) := rfl

private theorem stopped_source_sum_L2_error_pullback
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (X I : ContinuousPath → ContinuousPath) (T : ℝ≥0) (n : ℕ)
    (hS : Measurable (stoppedNoiseSum p X (fun w : ContinuousPath => w) T n))
    (hI : Measurable I) :
    eLpNorm (fun ω : Ω => stoppedNoiseSum p (fun η : Ω => X (W η)) W T n ω-I (W ω) T) 2 μ=
      eLpNorm (fun w : ContinuousPath => stoppedNoiseSum p X (fun v : ContinuousPath => v) T n w-I w T) 2 pathLaw := by
  simpa only [stopped_source_sum_composition] using
    filtered_brownian_L2_error_pullback μ F W hW
      (stoppedNoiseSum p X (fun w : ContinuousPath => w) T n)
      (fun w : ContinuousPath => I w T) hS ((ContinuousMap.measurable_eval T).comp hI)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
