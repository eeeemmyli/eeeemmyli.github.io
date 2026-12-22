module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Data.Finset.Max

/-! Primitive filtered Brownian fields produce genuine finite-family
independence of deterministic increments. No independence of the previous
vector or Brownian path-law equality is assumed. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem filtered_brownian_hasIndepIncrements
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) :
    HasIndepIncrements (fun t ω => W ω t) μ := by
  classical
  intro n t ht
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S A hA
  revert hA
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax IH =>
    intro hA
    have ha : a∉S := by
      intro ha
      exact (lt_irrefl a) (hmax a ha)
    have hprev (j : Fin n) (hj : j∈S) :
        Measurable[F (t a.castSucc)] (fun ω : Ω => W ω (t j.succ)-W ω (t j.castSucc)) := by
      have hja : j<a := hmax j hj
      have hsucc : j.succ≤a.castSucc := by
        change j.val+1≤a.val
        exact Nat.succ_le_of_lt hja
      have hcast : j.castSucc≤a.castSucc := by exact_mod_cast hja.le
      exact ((hW.adapted (t j.succ)).mono (F.mono (ht hsucc)) le_rfl).sub
        ((hW.adapted (t j.castSucc)).mono (F.mono (ht hcast)) le_rfl)
    have hpast : MeasurableSet[F (t a.castSucc)]
        (⋂ j∈S,(fun ω : Ω => W ω (t j.succ)-W ω (t j.castSucc)) ⁻¹' A j) := by
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro hj
      exact (hprev j hj) (hA j (Finset.mem_insert_of_mem hj))
    have hsingle : MeasurableSet[MeasurableSpace.comap
        (fun ω : Ω => W ω (t a.succ)-W ω (t a.castSucc)) (inferInstance : MeasurableSpace ℝ)]
        ((fun ω : Ω => W ω (t a.succ)-W ω (t a.castSucc)) ⁻¹' A a) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A a,hA a (Finset.mem_insert_self a S),rfl⟩
    have hind := (Indep_iff _ _ μ).mp
      (hW.incrementIndependent (t a.castSucc) (t a.succ)
        (ht (Fin.castSucc_le_succ a))).symm
    have hprod := hind _ _ hsingle hpast
    have heq :
        (⋂ j∈insert a S,(fun ω : Ω => W ω (t j.succ)-W ω (t j.castSucc)) ⁻¹' A j)=
        ((fun ω : Ω => W ω (t a.succ)-W ω (t a.castSucc)) ⁻¹' A a) ∩
        (⋂ j∈S,(fun ω : Ω => W ω (t j.succ)-W ω (t j.castSucc)) ⁻¹' A j) := by
      ext ω
      simp
    rw [heq,hprod,IH (fun j hj => hA j (Finset.mem_insert_of_mem hj)),Finset.prod_insert ha]

private theorem filtered_brownian_eval_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (t : ℝ≥0) :
    HasLaw (fun ω : Ω => W ω t) (gaussianReal 0 t) μ := by
  have hInc : HasLaw (fun ω : Ω => W ω t-W ω 0) (gaussianReal 0 t) μ := by
    refine ⟨(((ContinuousMap.measurable_eval t).comp hW.measurable).sub
      ((ContinuousMap.measurable_eval 0).comp hW.measurable)).aemeasurable,?_⟩
    simpa using hW.gaussianIncrement 0 t zero_le
  apply hInc.congr
  filter_upwards [hW.initial] with ω hω
  simp only [hω,sub_zero]

private theorem filtered_brownian_isPreBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) :
    IsPreBrownianReal (fun t ω => W ω t) μ := by
  exact HasIndepIncrements.isPreBrownianReal_of_hasLaw
    (filtered_brownian_eval_hasLaw μ F W hW)
    (filtered_brownian_hasIndepIncrements μ F W hW)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
