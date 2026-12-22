module

import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

   
                                                                                   
                                                                               
                                                                                 
                                                                                 
  
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Preorder
open scoped MeasureTheory
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction
noncomputable section

private abbrev History (n : ℕ) := ∀ _ : Finset.Iic n, ℝ

private def finitePrefixKernel (n : ℕ) (ρ : Measure (History n × ℝ))
    [IsProbabilityMeasure ρ] : Kernel (History n) ℝ :=
  condDistrib Prod.snd Prod.fst ρ

private theorem finitePrefixKernel_markov (n : ℕ) (ρ : Measure (History n × ℝ))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (finitePrefixKernel n ρ) := by
  unfold finitePrefixKernel
  infer_instance

private theorem finitePrefixKernel_disintegration (n : ℕ)
    (ρ : Measure (History n × ℝ)) [IsProbabilityMeasure ρ] :
    (ρ.map Prod.fst) ⊗ₘ finitePrefixKernel n ρ = ρ := by
  unfold finitePrefixKernel
  have h := compProd_map_condDistrib
    (μ := ρ) (X := Prod.fst) (Y := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  change (ρ.map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst ρ = ρ.map id at h
  simpa only [Measure.map_id] using h

private theorem consistent_prefix_extension (n : ℕ)
    (ν : Measure (History n)) (ρ : Measure (History n × ℝ))
    [IsProbabilityMeasure ρ] (hprefix : ρ.map Prod.fst = ν) :
    ν ⊗ₘ finitePrefixKernel n ρ = ρ := by
  rw [← hprefix]
  exact finitePrefixKernel_disintegration n ρ

private def countablePrefixLaw (μ₀ : Measure ℝ)
    (ρ : (n : ℕ) → Measure (History n × ℝ))
    [∀ n, IsProbabilityMeasure (ρ n)] : Measure (ℕ → ℝ) := by
  letI : ∀ n, IsMarkovKernel (finitePrefixKernel n (ρ n)) :=
    fun n => finitePrefixKernel_markov n (ρ n)
  exact Kernel.trajMeasure (X := fun _ : ℕ => ℝ) μ₀
    (fun n => finitePrefixKernel n (ρ n))

private theorem countablePrefixLaw_probability (μ₀ : Measure ℝ)
    (ρ : (n : ℕ) → Measure (History n × ℝ))
    [IsProbabilityMeasure μ₀] [∀ n, IsProbabilityMeasure (ρ n)] :
    IsProbabilityMeasure (countablePrefixLaw μ₀ ρ) := by
  unfold countablePrefixLaw
  infer_instance

private theorem countablePrefixLaw_next_history (μ₀ : Measure ℝ)
    (ρ : (n : ℕ) → Measure (History n × ℝ))
    [IsProbabilityMeasure μ₀] [∀ n, IsProbabilityMeasure (ρ n)] (n : ℕ) :
    (countablePrefixLaw μ₀ ρ).map (frestrictLe n) ⊗ₘ finitePrefixKernel n (ρ n) =
      (countablePrefixLaw μ₀ ρ).map (fun x => (frestrictLe n x, x (n + 1))) := by
  letI : ∀ n, IsMarkovKernel (finitePrefixKernel n (ρ n)) :=
    fun n => finitePrefixKernel_markov n (ρ n)
  unfold countablePrefixLaw
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction
