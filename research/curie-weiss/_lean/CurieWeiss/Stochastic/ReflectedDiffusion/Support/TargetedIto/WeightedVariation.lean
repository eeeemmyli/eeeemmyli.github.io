module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ResponseQuadraticAlgebra

/-! Actual response weighted quadratic correction along every cofinal
subsequence whose actual Brownian quadratic variation converges. No
independence between weights, Brownian increments or variation is assumed. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem weighted_cross_square_bound {ι : Type*} [Fintype ι]
    (c u v : ι → ℝ) (C : ℝ) (hC : 0≤C) (hc : ∀ i,|c i|≤C) :
    (∑ i,c i*u i*v i)^2≤C^2*(∑ i,(u i)^2)*(∑ i,(v i)^2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => c i*u i) v
  have hu : (∑ i,(c i*u i)^2)≤C^2*(∑ i,(u i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have H := mul_self_le_mul_self (abs_nonneg (c i)) (hc i)
    have H' : (c i)^2≤C^2 := by simpa only [←pow_two,sq_abs] using H
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right H' (sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg (fun i _ => sq_nonneg _)))

private theorem weighted_square_sum_abs_bound {ι : Type*} [Fintype ι]
    (c v : ι → ℝ) (C : ℝ) (hC : 0≤C) (hc : ∀ i,|c i|≤C) :
    |∑ i,c i*(v i)^2|≤C*(∑ i,(v i)^2) := by
  calc
    _ ≤ ∑ i,|c i*(v i)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,C*(v i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (sq_nonneg (v i))]
      exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

private theorem actual_weighted_response_noise_correction_subsequence
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (c : (n : ℕ) → Fin (2^n) → ℝ) (C : ℝ) (hC : 0≤C)
    (hc : ∀ n i,|c n i|≤C)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hNoise : Tendsto (fun n => actualDyadicNoiseSquareSum T (ns n) W) atTop (𝓝 (T:ℝ))) :
    Tendsto (fun n => ∑ i : Fin (2^(ns n)),c (ns n) i*
      ((canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T (ns n) i).val+dyadicStepWidth T (ns n))-
        canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T (ns n) i).val)^2-
       (W ((dyadicLeft T (ns n) i).val+dyadicStepWidth T (ns n))-W (dyadicLeft T (ns n) i).val)^2))
      atTop (𝓝 0) := by
  let U (n : ℕ) (i : Fin (2^n)) : ℝ :=
    W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val
  let A := canonicalFiniteVariation h hp z hz f L hf hh W
  let V (n : ℕ) (i : Fin (2^n)) : ℝ :=
    A ((dyadicLeft T n i).val+dyadicStepWidth T n)-A (dyadicLeft T n i).val
  let X (n : ℕ) : ℝ := ∑ i : Fin (2^n),c n i*U n i*V n i
  let Y (n : ℕ) : ℝ := ∑ i : Fin (2^n),c n i*(V n i)^2
  have hA := (actualDyadicFiniteVariationSquareSum_tendsto_zero h hp z hz f L hf hh W T).comp hns
  have hXbound (n : ℕ) : (X n)^2≤C^2*actualDyadicNoiseSquareSum T n W*
      actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T n :=
    weighted_cross_square_bound (c n) (U n) (V n) C hC (hc n)
  have hYbound (n : ℕ) : |Y n|≤C*actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T n :=
    weighted_square_sum_abs_bound (c n) (V n) C hC (hc n)
  have hcost : Tendsto (fun n => C^2*actualDyadicNoiseSquareSum T (ns n) W*
      actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T (ns n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds.mul hNoise).mul hA
  have hXsq : Tendsto (fun n => (X (ns n))^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => hXbound (ns n)) hcost
  have hX : Tendsto (fun n => X (ns n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hXsq.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
    rw [Real.dist_eq,sub_zero]
    nlinarith [sq_abs (X (ns n)),abs_nonneg (X (ns n))]
  have hYabs : Tendsto (fun n => |Y (ns n)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => hYbound (ns n))
    simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds (x:=C)).mul hA
  have hY : Tendsto (fun n => Y (ns n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hYabs.eventually (gt_mem_nhds hε)] with n hn
    simpa only [Real.dist_eq,sub_zero] using hn
  have he (n : ℕ) : (∑ i : Fin (2^n),c n i*
      ((canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
        canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)^2-
       (W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val)^2))=2*X n+Y n := by
    dsimp [X,Y]
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [canonicalResponse_noise_decomposition,canonicalResponse_noise_decomposition]
    dsimp [U,V,A]
    ring
  simp_rw [he]
  simpa only [mul_zero,add_zero] using (tendsto_const_nhds.mul hX).add hY

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
