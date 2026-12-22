module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicFractionGeometry
import Mathlib.Algebra.Order.Floor.Semiring
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open StochasticIntegration
noncomputable section

                                                                            
                                         
private theorem generic_dyadic_floor_approximation
    (T s : ℝ≥0) (hT : 0<T) (hs : s≤T) :
    let k : ℕ → ℕ := fun n => ⌊s/dyadicStepWidth T n⌋₊;
    let a : ℕ → ℝ≥0 := fun n => (k n:ℝ≥0)*dyadicStepWidth T n;
    (∀ n,k n≤2^n) ∧ (∀ n,a n≤s) ∧ Tendsto a atTop (𝓝 s) := by
  dsimp only
  let k (n : ℕ) : ℕ := ⌊s/dyadicStepWidth T n⌋₊
  let a (n : ℕ) : ℝ≥0 := (k n:ℝ≥0)*dyadicStepWidth T n
  have hu (n : ℕ) : 0<dyadicStepWidth T n := by
    unfold dyadicStepWidth
    positivity
  have htotal (n : ℕ) : ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n=T := by
    exact actual_dyadic_clock_total T n
  have hk (n : ℕ) : k n≤2^n := by
    apply Nat.floor_le_of_le
    exact (div_le_iff₀ (hu n)).2 (by simpa only [htotal] using hs)
  have ha (n : ℕ) : a n≤s := by
    calc
      _ ≤ (s/dyadicStepWidth T n)*dyadicStepWidth T n :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) zero_le
      _ = s := div_mul_cancel₀ _ (ne_of_gt (hu n))
  have hg (n : ℕ) : (s:ℝ)-(a n:ℝ)<(dyadicStepWidth T n:ℝ) := by
    have h := (div_lt_iff₀ (hu n)).1 (Nat.lt_floor_add_one (s/dyadicStepWidth T n))
    have h' : (s:ℝ)<((a n:ℝ)+(dyadicStepWidth T n:ℝ)) := by
      exact_mod_cast (show s<a n+dyadicStepWidth T n from by
        simpa only [a,k,add_mul,one_mul] using h)
    linarith
  refine ⟨hk,ha,?_⟩
  apply NNReal.tendsto_coe.mp
  have hw : Tendsto (fun n => (dyadicStepWidth T n:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Nat.cast_one,NNReal.coe_one,one_mul,Nat.add_zero] using
      generic_dyadic_fraction_coarse_mesh_tendsto_zero T 1 0
  have hgap : Tendsto (fun n => (s:ℝ)-(a n:ℝ)) atTop (𝓝 (0:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
      (fun n => sub_nonneg.mpr (by exact_mod_cast ha n)) (fun n => (hg n).le)
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (s:ℝ)) atTop (𝓝 (s:ℝ))).sub hgap
  simpa only [sub_sub_cancel,sub_zero] using h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
