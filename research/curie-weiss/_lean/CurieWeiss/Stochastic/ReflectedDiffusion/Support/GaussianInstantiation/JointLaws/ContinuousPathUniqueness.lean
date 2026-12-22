module

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective

                                                                                      
                                                                                                
set_option autoImplicit false
open MeasureTheory MeasurableSpace Set
open scoped NNReal
namespace CurieWeiss.Stochastic.Brownian.JointLaws
noncomputable section

private theorem continuous_path_borel_eq_comap_eval :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.comap
      (fun f : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => f t) inferInstance := by
  rw [MeasurableSpace.comap_process_pi (fun t : ℝ≥0 => fun f : C(ℝ≥0, ℝ) => f t)]
  exact ContinuousMap.measurableSpace_eq_iSup_comap_eval

private theorem continuous_path_law_unique_of_joint_fdd
    (μ ν : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hjoint : ∀ I : Finset ℝ≥0,
      μ.map (fun f : C(ℝ≥0, ℝ) => fun t : I => f t.val) =
      ν.map (fun f : C(ℝ≥0, ℝ) => fun t : I => f t.val)) : μ=ν := by
  let evalPath : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun f => fun t => f t
  have heval : Measurable evalPath := Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)
  let P : (I : Finset ℝ≥0) → Measure (∀ _ : I, ℝ) := fun I => (μ.map evalPath).map I.restrict
  have hμ : IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (μ.map evalPath) P := fun I => rfl
  have hν : IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (ν.map evalPath) P := by
    intro I
    change (ν.map evalPath).map I.restrict = (μ.map evalPath).map I.restrict
    have hr : Measurable (I.restrict : (ℝ≥0 → ℝ) → (∀ _ : I, ℝ)) :=
      Measurable.of_eval (fun t : I => measurable_pi_apply t.val)
    calc
      _ = ν.map (fun f : C(ℝ≥0, ℝ) => fun t : I => f t.val) := Measure.map_map hr heval
      _ = μ.map (fun f : C(ℝ≥0, ℝ) => fun t : I => f t.val) := (hjoint I).symm
      _ = _ := (Measure.map_map hr heval).symm
  have hpaths : μ.map evalPath = ν.map evalPath := hμ.unique hν
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap evalPath inferInstance] S := by
    rwa [← continuous_path_borel_eq_comap_eval]
  obtain ⟨T,hT,hpre⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  calc
    μ S = (μ.map evalPath) T := by rw [Measure.map_apply heval hT, hpre]
    _ = (ν.map evalPath) T := congrArg (fun ρ : Measure (ℝ≥0 → ℝ) => ρ T) hpaths
    _ = ν S := by rw [Measure.map_apply heval hT, hpre]

end
end CurieWeiss.Stochastic.Brownian.JointLaws
