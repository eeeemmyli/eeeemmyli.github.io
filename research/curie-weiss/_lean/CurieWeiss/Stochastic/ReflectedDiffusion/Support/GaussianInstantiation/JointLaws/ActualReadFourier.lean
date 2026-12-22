module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.JointLaws.ProjectiveReadFourier
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.JointLaws.FiniteCoordinateGaussian
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.PathLaw
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.MeasurableExtension

                                                                                                   
                                                                        
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Preorder Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.JointLaws
noncomputable section
open CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction
open CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization

private theorem actual_countable_read_fourier {ι : Type*} [Fintype ι]
    (t : ℕ → ℝ≥0) (idx : ι → ℕ) (a : ι → ℝ) :
    (∫ x : ℕ → ℝ, Complex.exp (((∑ i : ι, a i*x (idx i)) : ℝ)*Complex.I) ∂gaussianSequenceLaw t) =
      Complex.exp (-((∑ i : ι, ∑ j : ι,
        a i*a j*min ((t (idx i)) : ℝ) ((t (idx j)) : ℝ)) : ℂ)/2) := by
  classical
  let M : ℕ := Finset.univ.sup idx
  have hi : ∀ i, idx i≤M := fun i => Finset.le_sup (Finset.mem_univ i)
  let r : ι → timeSet t M := fun i => ⟨t (idx i), time_mem t M ⟨idx i, Finset.mem_Iic.mpr (hi i)⟩⟩
  let F : (ι → ℝ) → ℂ := fun v => Complex.exp (((∑ i : ι, a i*v i) : ℝ)*Complex.I)
  let X : (ℕ → ℝ) → (ι → ℝ) := fun x i => x (idx i)
  let Y : (timeSet t M → ℝ) → (ι → ℝ) := fun z i => z (r i)
  have hF : Measurable F := by fun_prop
  have hX : Measurable X := Measurable.of_eval (fun i => measurable_pi_apply (idx i))
  have hY : Measurable Y := Measurable.of_eval (fun i => measurable_pi_apply (r i))
  have hx : (∫ v, F v ∂(gaussianSequenceLaw t).map X) = ∫ x, F (X x) ∂gaussianSequenceLaw t :=
    integral_map hX.aemeasurable hF.aestronglyMeasurable
  have hy : (∫ v, F v ∂(BrownianReal.projectiveFamily (timeSet t M)).map Y) =
      ∫ z, F (Y z) ∂BrownianReal.projectiveFamily (timeSet t M) :=
    integral_map hY.aemeasurable hF.aestronglyMeasurable
  have hLaw := actual_finite_coordinate_reindex_law t idx M hi
  change (gaussianSequenceLaw t).map X = (BrownianReal.projectiveFamily (timeSet t M)).map Y at hLaw
  calc
    _ = ∫ v, F v ∂(gaussianSequenceLaw t).map X := hx.symm
    _ = ∫ v, F v ∂(BrownianReal.projectiveFamily (timeSet t M)).map Y :=
      congrArg (fun μ : Measure (ι → ℝ) => ∫ v, F v ∂μ) hLaw
    _ = ∫ z, F (Y z) ∂BrownianReal.projectiveFamily (timeSet t M) := hy
    _ = _ := projective_read_fourier_explicit (timeSet t M) r a

private theorem actual_path_dyadic_read_fourier {ι : Type*} [Fintype ι]
    (idx : ι → ℕ) (a : ι → ℝ) :
    (∫ f : C(ℝ≥0, ℝ), Complex.exp (((∑ i : ι, a i*f (dyadicTime (idx i))) : ℝ)*Complex.I) ∂pathLaw) =
      Complex.exp (-((∑ i : ι, ∑ j : ι,
        a i*a j*min ((dyadicTime (idx i)) : ℝ) ((dyadicTime (idx j)) : ℝ)) : ℂ)/2) := by
  classical
  let F : (ℕ → ℝ) → ℂ := fun x => Complex.exp (((∑ i : ι, a i*x (idx i)) : ℝ)*Complex.I)
  let G : C(ℝ≥0, ℝ) → ℂ := fun f => Complex.exp (((∑ i : ι, a i*f (dyadicTime (idx i))) : ℝ)*Complex.I)
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := by
    have hv : Measurable (fun f : C(ℝ≥0, ℝ) => fun i : ι => f (dyadicTime (idx i))) :=
      Measurable.of_eval (fun i => ContinuousMap.measurable_eval (dyadicTime (idx i)))
    have ht : Measurable (fun v : ι → ℝ => Complex.exp (((∑ i : ι, a i*v i) : ℝ)*Complex.I)) := by fun_prop
    exact ht.comp hv
  have hgood : (fun x : GoodSample => G (extension x)) = (fun x : GoodSample => F x.val) := by
    funext x
    dsimp only [F,G]
    simp_rw [extension_agrees]
  calc
    _ = ∫ x : GoodSample, G (extension x) ∂goodLaw :=
      integral_map extension_measurable.aemeasurable hG.aestronglyMeasurable
    _ = ∫ x : GoodSample, F x.val ∂goodLaw := by rw [hgood]
    _ = ∫ x : ℕ → ℝ, F x ∂goodLaw.map (Subtype.val : GoodSample → (ℕ → ℝ)) :=
      (integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x : ℕ → ℝ, F x ∂gaussianSequenceLaw dyadicTime := by rw [goodLaw_map_val]
    _ = _ := actual_countable_read_fourier dyadicTime idx a

private theorem actual_path_dyadic_floor_fourier {ι : Type*} [Fintype ι]
    (τ : ι → ℝ≥0) (a : ι → ℝ) (n : ℕ) :
    (∫ f : C(ℝ≥0, ℝ), Complex.exp (((∑ i : ι, a i*f (dyadicFloorTime (τ i) n)) : ℝ)*Complex.I) ∂pathLaw) =
      Complex.exp (-((∑ i : ι, ∑ j : ι,
        a i*a j*min ((dyadicFloorTime (τ i) n) : ℝ) ((dyadicFloorTime (τ j) n) : ℝ)) : ℂ)/2) := by
  exact actual_path_dyadic_read_fourier (fun i => Nat.pair n (dyadicFloorIndex (τ i) n)) a

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.JointLaws
