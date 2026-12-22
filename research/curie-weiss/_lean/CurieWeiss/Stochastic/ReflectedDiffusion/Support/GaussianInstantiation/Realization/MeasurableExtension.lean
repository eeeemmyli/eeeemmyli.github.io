module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.GoodUniqueBridge
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

   
                                                                      
                                                                   
                                                                    
                                      
  
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
noncomputable section

private abbrev GoodSample := {x : ℕ → ℝ // x ∈ dyadicGood}

private def extension (x : GoodSample) : C(ℝ≥0, ℝ) :=
  Classical.choose (good_continuous_extension_existsUnique x.val x.property).exists

private theorem extension_agrees (x : GoodSample) (i : ℕ) :
    extension x (dyadicTime i) = x.val i :=
  Classical.choose_spec (good_continuous_extension_existsUnique x.val x.property).exists i

private theorem extension_unique (x : GoodSample) (f : C(ℝ≥0, ℝ))
    (hf : ∀ i : ℕ, f (dyadicTime i) = x.val i) : f = extension x := by
  exact (good_continuous_extension_existsUnique x.val x.property).unique hf (extension_agrees x)

private theorem extension_characterization (x : GoodSample) (f : C(ℝ≥0, ℝ)) :
    f = extension x ↔ ∀ i : ℕ, f (dyadicTime i) = x.val i := by
  constructor
  · intro h
    rw [h]
    exact extension_agrees x
  · exact extension_unique x f

private theorem extension_floor_limit (x : GoodSample) (s : ℝ≥0) :
    Tendsto (fun n : ℕ => floorApproximant x.val s n) atTop (𝓝 (extension x s)) :=
  good_extension_floor_limit x.val x.property (extension x) (extension_agrees x) s

private theorem extension_eval_measurable (s : ℝ≥0) :
    Measurable (fun x : GoodSample => extension x s) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n : ℕ => fun x : GoodSample => floorApproximant x.val s n)
  · intro n
    exact (measurable_pi_apply (X := fun _ : ℕ => ℝ)
      (Nat.pair n (dyadicFloorIndex s n))).comp measurable_subtype_coe
  · apply tendsto_pi_nhds.mpr
    intro x
    exact extension_floor_limit x s

private theorem extension_measurable : Measurable extension := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact extension_eval_measurable s

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
