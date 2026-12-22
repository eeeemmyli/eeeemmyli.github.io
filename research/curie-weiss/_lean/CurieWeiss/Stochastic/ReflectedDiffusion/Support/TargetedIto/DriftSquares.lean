module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DriftPrimitive
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.QuadraticVariation.DyadicLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit

/-! Actual drift quadratic-variation cost, with a produced compact-path bound.
The finite drift coefficient depends on the actual path/parameters, not on n.
No expectation or parameter-uniform coefficient bound is assumed. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualDyadicDriftSquareSum (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n), (canonicalDriftPart h hp z hz f L hf hh W
    ((dyadicLeft T n i).val+dyadicStepWidth T n)-
    canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val)^2

private theorem actualDyadicDriftSquareSum_produced_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      actualDyadicDriftSquareSum h hp z hz f L hf hh W T n≤C*(dyadicStepWidth T n:ℝ) := by
  obtain ⟨M,hM0,hM⟩ := canonicalDriftPart_compact_profile_bound h hp z hz f L hf hh W T
  refine ⟨M^2*(T:ℝ),mul_nonneg (sq_nonneg _) T.coe_nonneg,?_⟩
  intro n
  let D := canonicalDriftPart h hp z hz f L hf hh W
  change (∑ i : Fin (2^n), (D ((dyadicLeft T n i).val+dyadicStepWidth T n)-
    D (dyadicLeft T n i).val)^2)≤ _
  calc
    _ ≤ ∑ _i : Fin (2^n), (M*(dyadicStepWidth T n:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro i _
      have H := canonicalDriftPart_increment_bound h hp z hz f L hf hh W T M hM
        (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n)
        (le_add_of_nonneg_right zero_le) (actual_dyadic_right_endpoint_le T n i)
      rw [NNReal.coe_add,add_sub_cancel_left] at H
      have hs := mul_self_le_mul_self (abs_nonneg _) H
      simpa only [←pow_two,sq_abs] using hs
    _ = M^2*(∑ _i : Fin (2^n), (dyadicStepWidth T n:ℝ)^2) := by
      simp only [mul_pow,Finset.mul_sum]
    _ = (M^2*(T:ℝ))*(dyadicStepWidth T n:ℝ) := by
      rw [actual_dyadic_squared_width_sum]
      ring

private theorem actualDyadicDriftSquareSum_tendsto_zero
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    Tendsto (actualDyadicDriftSquareSum h hp z hz f L hf hh W T) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := actualDyadicDriftSquareSum_produced_bound h hp z hz f L hf hh W T
  have ht : Tendsto (fun n : ℕ => C*(dyadicStepWidth T n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (actual_dyadic_mesh_tendsto_zero T)
  exact squeeze_zero (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hC ht

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
