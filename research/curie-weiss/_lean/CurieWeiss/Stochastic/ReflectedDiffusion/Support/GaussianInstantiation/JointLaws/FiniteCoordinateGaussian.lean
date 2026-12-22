module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.CoordinateLaws
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicDensity
import Mathlib.Probability.Distributions.Gaussian.Basic

/-! Actual JOINT finite-coordinate laws of the admitted countable Gaussian construction.
Repeated indices, repeated times, zero time and singular covariance are all permitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Preorder Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section
open CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction

private theorem actual_finite_coordinate_reindex_law {ι : Type*} [Fintype ι]
    (t : ℕ → ℝ≥0) (idx : ι → ℕ) (M : ℕ) (hidx : ∀ i, idx i≤M) :
    (gaussianSequenceLaw t).map (fun x : ℕ → ℝ => fun i : ι => x (idx i)) =
      (BrownianReal.projectiveFamily (timeSet t M)).map
        (fun z : timeSet t M → ℝ => fun i : ι =>
          z ⟨t (idx i), time_mem t M ⟨idx i, Finset.mem_Iic.mpr (hidx i)⟩⟩) := by
  let read : History M → (ι → ℝ) := fun h i => h ⟨idx i, Finset.mem_Iic.mpr (hidx i)⟩
  have hm : Measurable read := Measurable.of_eval (fun i => measurable_pi_apply _)
  have hr : Measurable (frestrictLe (π := fun _ : ℕ => ℝ) M) :=
    Preorder.measurable_frestrictLe (X := fun _ : ℕ => ℝ) M
  have he1 : read ∘ frestrictLe (π := fun _ : ℕ => ℝ) M =
      (fun x : ℕ → ℝ => fun i : ι => x (idx i)) := rfl
  have he2 : read ∘ gaussianPrefixRead t M =
      (fun z : timeSet t M → ℝ => fun i : ι =>
        z ⟨t (idx i), time_mem t M ⟨idx i, Finset.mem_Iic.mpr (hidx i)⟩⟩) := rfl
  calc
    _ = ((gaussianSequenceLaw t).map (frestrictLe (π := fun _ : ℕ => ℝ) M)).map read := by
      rw [Measure.map_map hm hr, he1]
    _ = (gaussianPrefixLaw t M).map read := by rw [gaussianSequenceLaw_prefix]
    _ = _ := by rw [gaussianPrefixLaw, Measure.map_map hm (gaussianPrefixRead_measurable t M), he2]

private theorem actual_finite_coordinate_isGaussian {ι : Type*} [Fintype ι]
    (t : ℕ → ℝ≥0) (idx : ι → ℕ) :
    IsGaussian ((gaussianSequenceLaw t).map (fun x : ℕ → ℝ => fun i : ι => x (idx i))) := by
  classical
  let M := Finset.univ.sup idx
  have hi : ∀ i, idx i≤M := fun i => Finset.le_sup (Finset.mem_univ i)
  rw [actual_finite_coordinate_reindex_law t idx M hi]
  let L : (timeSet t M → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi
    (fun i => ContinuousLinearMap.proj (R := ℝ)
      (⟨t (idx i), time_mem t M ⟨idx i, Finset.mem_Iic.mpr (hi i)⟩⟩ : timeSet t M))
  change IsGaussian ((BrownianReal.projectiveFamily (timeSet t M)).map L)
  infer_instance

private theorem actual_dyadic_floor_joint_isGaussian (I : Finset ℝ≥0) (n : ℕ) :
    IsGaussian ((gaussianSequenceLaw dyadicTime).map
      (fun x : ℕ → ℝ => fun s : I => x (Nat.pair n (dyadicFloorIndex s.val n)))) :=
  actual_finite_coordinate_isGaussian dyadicTime (fun s : I => Nat.pair n (dyadicFloorIndex s.val n))

private theorem actual_dyadic_floor_joint_law (I : Finset ℝ≥0) (n : ℕ) :
    let idx : I → ℕ := fun s => Nat.pair n (dyadicFloorIndex s.val n)
    let M := Finset.univ.sup idx
    (gaussianSequenceLaw dyadicTime).map (fun x : ℕ → ℝ => fun s : I => x (idx s)) =
      (BrownianReal.projectiveFamily (timeSet dyadicTime M)).map
        (fun z : timeSet dyadicTime M → ℝ => fun s : I =>
          z ⟨dyadicFloorTime s.val n,
            time_mem dyadicTime M ⟨idx s, Finset.mem_Iic.mpr (Finset.le_sup (Finset.mem_univ s))⟩⟩) := by
  classical
  let idx : I → ℕ := fun s => Nat.pair n (dyadicFloorIndex s.val n)
  let M : ℕ := Finset.univ.sup idx
  have hi : ∀ s : I, idx s≤M := fun s => Finset.le_sup (Finset.mem_univ s)
  have h := actual_finite_coordinate_reindex_law dyadicTime idx M hi
  have hread : (fun z : timeSet dyadicTime M → ℝ => fun s : I =>
      z ⟨dyadicTime (idx s), time_mem dyadicTime M ⟨idx s, Finset.mem_Iic.mpr (hi s)⟩⟩) =
      (fun z : timeSet dyadicTime M → ℝ => fun s : I =>
      z ⟨dyadicFloorTime s.val n, time_mem dyadicTime M ⟨idx s, Finset.mem_Iic.mpr (hi s)⟩⟩) := by
    funext z s
    apply congrArg z
    apply Subtype.ext
    rfl
  have hmap := congrArg (fun f => (BrownianReal.projectiveFamily (timeSet dyadicTime M)).map f) hread
  exact h.trans hmap

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
