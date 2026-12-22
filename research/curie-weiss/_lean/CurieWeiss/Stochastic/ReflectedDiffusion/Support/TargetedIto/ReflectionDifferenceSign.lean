module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericContactSum
import all CurieWeiss.Stochastic.SourceDiffusion.Interface

/-! Reflection-difference limsup sign, in its explicit epsilon/eventual form.
This applies to arbitrary continuous source paths, not just canonical ones.
No expected regulator moment or general Stieltjes infrastructure is required. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private def sourceReflectionDifferenceSum (X Y R S : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n),(X (dyadicLeft T n i).val-Y (dyadicLeft T n i).val)*
    ((R ((dyadicLeft T n i).val+dyadicStepWidth T n)-R (dyadicLeft T n i).val)-
      (S ((dyadicLeft T n i).val+dyadicStepWidth T n)-S (dyadicLeft T n i).val))

private theorem source_reflection_difference_sum_le
    (X Y R S : C(ℝ≥0,ℝ)) (hX : ∀ t,-1≤X t) (hY : ∀ t,-1≤Y t)
    (hR : Monotone R) (hS : Monotone S) (T : ℝ≥0) (n : ℕ) :
    sourceReflectionDifferenceSum X Y R S T n≤sourceContactSum X R T n+sourceContactSum Y S T n := by
  rw [sourceReflectionDifferenceSum,sourceContactSum,sourceContactSum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let s := (dyadicLeft T n i).val
  let t := s+dyadicStepWidth T n
  have hst : s≤t := le_add_of_nonneg_right zero_le
  have hRa : 0≤R t-R s := sub_nonneg.mpr (hR hst)
  have hSa : 0≤S t-S s := sub_nonneg.mpr (hS hst)
  have hXa : 0≤X s+1 := by linarith [hX s]
  have hYa : 0≤Y s+1 := by linarith [hY s]
  have h1 := mul_nonneg hYa hRa
  have h2 := mul_nonneg hXa hSa
  change (X s-Y s)*((R t-R s)-(S t-S s))≤(X s+1)*(R t-R s)+(Y s+1)*(S t-S s)
  nlinarith [h1,h2]

private theorem source_reflection_difference_limsup_nonpos
    (X Y R S : C(ℝ≥0,ℝ)) (hX : ∀ t,-1≤X t) (hY : ∀ t,-1≤Y t)
    (hRzero : R 0=0) (hSzero : S 0=0) (hR : Monotone R) (hS : Monotone S)
    (hRc : ∀ s t,s≤t → (∀ r∈Ioc s t,-1<X r) → R t=R s)
    (hSc : ∀ s t,s≤t → (∀ r∈Ioc s t,-1<Y r) → S t=S s) (T : ℝ≥0) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,sourceReflectionDifferenceSum X Y R S T n<ε := by
  have hlim := (source_contact_sum_tendsto_zero X R hRzero hR hX hRc T).add
    (source_contact_sum_tendsto_zero Y S hSzero hS hY hSc T)
  intro ε hε
  have hevent : ∀ᶠ n : ℕ in atTop,sourceContactSum X R T n+sourceContactSum Y S T n<ε := by
    simpa only [zero_add] using hlim.eventually (gt_mem_nhds (show (0:ℝ)+0<ε by simpa only [zero_add] using hε))
  filter_upwards [hevent] with n hn
  exact (source_reflection_difference_sum_le X Y R S hX hY hR hS T n).trans_lt hn

private theorem stopped_source_reflection_difference_sign
    {Ω : Type*} [MeasurableSpace Ω] (p : CurieWeiss.Physical.Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hA : IsStoppedSourceSolution p v μ F W X R I)
    (hB : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    ∀ᵐ ω : Ω ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      sourceReflectionDifferenceSum (X ω) (Y ω) (R ω) (S ω) T n<ε := by
  filter_upwards [hA.physical,hB.physical,hA.regulatorInitial,hB.regulatorInitial,
    hA.regulatorMonotone,hB.regulatorMonotone,hA.regulatorContact,hB.regulatorContact]
    with ω hX hY hR0 hS0 hR hS hRc hSc
  apply source_reflection_difference_limsup_nonpos (X ω) (Y ω) (R ω) (S ω)
    (fun t => (hX t).1) (fun t => (hY t).1) hR0 hS0 hR hS
  · intro s t hst hfree
    exact (hRc s t hst hfree).symm
  · intro s t hst hfree
    exact (hSc s t hst hfree).symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
