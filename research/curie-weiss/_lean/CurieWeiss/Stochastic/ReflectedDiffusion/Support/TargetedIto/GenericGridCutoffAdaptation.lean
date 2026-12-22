module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedPastTest
import Mathlib.Probability.Martingale.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                         
                                                                               
private def genericGridFiltration
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (u : ℝ≥0) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq j := F ((j:ℝ≥0)*u)
  mono' := fun i j hij => F.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le)
  le' j := F.le _

private theorem generic_raw_grid_cutoff_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hWN : ∀ t,Measurable[F t] (fun ω => W ω t))
    (T : ℝ≥0) (n j : ℕ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : Icc 0 T → Ω → ℝ) (hHN : ∀ q,Measurable[F q.val] (H q)) :
    Measurable[F ((j:ℝ≥0)*dyadicStepWidth T n)]
      (genericRawStoppedDyadicSum T n
        (fun η => min (τ η) (((j:ℝ≥0)*dyadicStepWidth T n : ℝ≥0):ℝ≥0∞)) H W) := by
  unfold genericRawStoppedDyadicSum
  apply Finset.measurable_sum
  intro k _
  let u : ℝ≥0 := dyadicStepWidth T n
  let t : ℝ≥0 := (j:ℝ≥0)*u
  by_cases hkj : k.val<j
  · have hright : (dyadicLeft T n k).val+u≤t := by
      change (k.val:ℝ≥0)*u+u≤(j:ℝ≥0)*u
      calc
        _ = ((k.val+1:ℕ):ℝ≥0)*u := by push_cast;ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hkj) zero_le
    have hleft : (dyadicLeft T n k).val≤t := (le_add_of_nonneg_right zero_le).trans hright
    have hcoeff : Measurable[F t] (fun ω : Ω =>
        if ((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) then H (dyadicLeft T n k) ω else 0) :=
      Measurable.ite ((F.mono hleft) _ ((hτ.min_const t).measurableSet_gt _))
        ((hHN _).mono (F.mono hleft) le_rfl) measurable_const
    exact hcoeff.mul (((hWN _).mono (F.mono hright) le_rfl).sub
      ((hWN _).mono (F.mono hleft) le_rfl))
  · have htime : t≤(dyadicLeft T n k).val :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_gt hkj) zero_le
    have hfalse (ω : Ω) : ¬((dyadicLeft T n k).val:ℝ≥0∞)<min (τ ω) (t:ℝ≥0∞) :=
      not_lt_of_ge ((min_le_right _ _).trans (by exact_mod_cast htime))
    simpa only [show (j:ℝ≥0)*dyadicStepWidth T n=t from rfl,hfalse,if_false,zero_mul] using
      (measurable_const : Measurable[F t] (fun _ : Ω => (0:ℝ)))

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
