module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.PrefixLaws
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
Private actual countable Gaussian coordinate and increment laws. The measure
is literally the admitted finite-Gaussian Ionescu--Tulcea construction. No
Brownian process, continuous modification, or fourth-moment scale bound is
assumed. Repeated enumeration times and time zero are permitted.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Preorder Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section
open CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction

private def gaussianSequenceLaw (t : ℕ → ℝ≥0) : Measure (ℕ → ℝ) := by
  letI : ∀ k, IsProbabilityMeasure (gaussianPairLaw t k) := gaussianPairLaw_probability t
  exact countablePrefixLaw (gaussianReal 0 (t 0)) (gaussianPairLaw t)

private theorem gaussianSequenceLaw_probability (t : ℕ → ℝ≥0) :
    IsProbabilityMeasure (gaussianSequenceLaw t) := by
  letI : ∀ k, IsProbabilityMeasure (gaussianPairLaw t k) := gaussianPairLaw_probability t
  exact countablePrefixLaw_probability (gaussianReal 0 (t 0)) (gaussianPairLaw t)

private theorem gaussianSequenceLaw_prefix (t : ℕ → ℝ≥0) (n : ℕ) :
    (gaussianSequenceLaw t).map (frestrictLe (π := fun _ : ℕ => ℝ) n) = gaussianPrefixLaw t n := by
  exact actual_gaussian_countable_prefix_matching t n

private theorem actual_gaussian_coordinate_law (t : ℕ → ℝ≥0) (i : ℕ) :
    (gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i) = gaussianReal 0 (t i) := by
  let k : Finset.Iic i := ⟨i, by simp⟩
  let a : timeSet t i := ⟨t i, time_mem t i k⟩
  have hm : Measurable (fun h : History i => h k) :=
    measurable_pi_apply (X := fun _ : Finset.Iic i => ℝ) k
  have hrestrict : Measurable (frestrictLe (π := fun _ : ℕ => ℝ) i) :=
    Preorder.measurable_frestrictLe (X := fun _ : ℕ => ℝ) i
  have he1 : (fun h : History i => h k) ∘ frestrictLe (π := fun _ : ℕ => ℝ) i =
      (fun x : ℕ → ℝ => x i) := rfl
  have he2 : (fun h : History i => h k) ∘ gaussianPrefixRead t i =
      (fun x : timeSet t i → ℝ => x a) := rfl
  calc
    _ = ((gaussianSequenceLaw t).map (frestrictLe (π := fun _ : ℕ => ℝ) i)).map
        (fun h : History i => h k) := by rw [Measure.map_map hm hrestrict, he1]
    _ = (gaussianPrefixLaw t i).map (fun h : History i => h k) := by rw [gaussianSequenceLaw_prefix]
    _ = (BrownianReal.projectiveFamily (timeSet t i)).map
        (fun x : timeSet t i → ℝ => x a) := by
      rw [gaussianPrefixLaw, Measure.map_map hm (gaussianPrefixRead_measurable t i), he2]
    _ = _ := (BrownianReal.measurePreserving_eval_projectiveFamily a).map_eq

private theorem actual_gaussian_increment_law (t : ℕ → ℝ≥0) (i j : ℕ) :
    (gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i - x j) =
      gaussianReal 0 (nndist (t i) (t j)) := by
  let n : ℕ := max i j
  let ki : Finset.Iic n := ⟨i, Finset.mem_Iic.mpr (le_max_left i j)⟩
  let kj : Finset.Iic n := ⟨j, Finset.mem_Iic.mpr (le_max_right i j)⟩
  let a : timeSet t n := ⟨t i, time_mem t n ki⟩
  let b : timeSet t n := ⟨t j, time_mem t n kj⟩
  have hm : Measurable (fun h : History n => h ki - h kj) :=
    (measurable_pi_apply (X := fun _ : Finset.Iic n => ℝ) ki).sub
      (measurable_pi_apply (X := fun _ : Finset.Iic n => ℝ) kj)
  have hrestrict : Measurable (frestrictLe (π := fun _ : ℕ => ℝ) n) :=
    Preorder.measurable_frestrictLe (X := fun _ : ℕ => ℝ) n
  have he1 : (fun h : History n => h ki - h kj) ∘ frestrictLe (π := fun _ : ℕ => ℝ) n =
      (fun x : ℕ → ℝ => x i - x j) := rfl
  have he2 : (fun h : History n => h ki - h kj) ∘ gaussianPrefixRead t n =
      (fun x : timeSet t n → ℝ => x a - x b) := rfl
  calc
    _ = ((gaussianSequenceLaw t).map (frestrictLe (π := fun _ : ℕ => ℝ) n)).map
        (fun h : History n => h ki - h kj) := by rw [Measure.map_map hm hrestrict, he1]
    _ = (gaussianPrefixLaw t n).map (fun h : History n => h ki - h kj) := by rw [gaussianSequenceLaw_prefix]
    _ = (BrownianReal.projectiveFamily (timeSet t n)).map
        (fun x : timeSet t n → ℝ => x a - x b) := by
      rw [gaussianPrefixLaw, Measure.map_map hm (gaussianPrefixRead_measurable t n), he2]
    _ = _ := (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily (timeSet t n) a b).map_eq

private theorem actual_increment_memLp_four (t : ℕ → ℝ≥0) (i j : ℕ) :
    MemLp (fun x : ℕ → ℝ => x i - x j) (4 : ℝ≥0∞) (gaussianSequenceLaw t) := by
  have hm : Measurable (fun x : ℕ → ℝ => x i - x j) :=
    (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hg : MemLp (fun z : ℝ => z) (4 : ℝ≥0∞)
      ((gaussianSequenceLaw t).map (fun x : ℕ → ℝ => x i - x j)) := by
    rw [actual_gaussian_increment_law]
    exact memLp_id_gaussianReal' (4 : ℝ≥0∞) (by norm_num)
  simpa only [Function.comp_def, id_eq] using hg.comp_of_map hm.aemeasurable

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
