module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ContactOscillation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit

/-! Actual regulator partition sums converge to the boundary coefficient times
the actual correction. All assertions are pathwise at fixed parameters. No
expected K_T, abstract Stieltjes integral or source-SDE assumption is used. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualDyadicContactSum (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n), g (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)*
    (canonicalCorrection h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val)

private theorem actualDyadicContactSum_error_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (g : ℝ → ℝ)
    (hG : ContinuousOn (fun r : ℝ≥0 => g (canonicalResponseMap h hp z hz f L hf hh W r)) (Icc 0 T)) :
    ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ n : ℕ, (dyadicStepWidth T n:ℝ)<δ →
      |actualDyadicContactSum h hp z hz f L hf hh W T g n-
        g (-1)*canonicalCorrection h hp z hz f L hf hh W T| ≤
        ε*canonicalCorrection h hp z hz f L hf hh W T := by
  intro ε hε
  obtain ⟨δ,hδ,hcell⟩ := canonicalCorrection_uniform_contact_cell_cost
    h hp z hz f L hf hh W T g hG ε hε
  refine ⟨δ,hδ,?_⟩
  intro n hn
  let K := canonicalCorrection h hp z hz f L hf hh W
  let Z := canonicalResponseMap h hp z hz f L hf hh W
  have hzero : K 0=0 := canonicalCorrection_initial h hp z hz f L hf hh W
  have htel : (∑ i : Fin (2^n), (K ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      K (dyadicLeft T n i).val))=K T := by
    rw [actual_dyadic_continuous_increment_sum,hzero,sub_zero]
  have hsplit : (∑ i : Fin (2^n), (g (Z (dyadicLeft T n i).val)-g (-1))*
      (K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val))=
      actualDyadicContactSum h hp z hz f L hf hh W T g n-g (-1)*K T := by
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,htel]
    rfl
  rw [←hsplit]
  calc
    _ ≤ ∑ i : Fin (2^n), |(g (Z (dyadicLeft T n i).val)-g (-1))*
        (K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2^n), ε*(K ((dyadicLeft T n i).val+dyadicStepWidth T n)-
        K (dyadicLeft T n i).val) := by
      apply Finset.sum_le_sum
      intro i _
      apply hcell (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n)
        (le_add_of_nonneg_right zero_le) (actual_dyadic_right_endpoint_le T n i)
      rw [NNReal.coe_add]
      linarith
    _ = ε*K T := by rw [←Finset.mul_sum,htel]

private theorem actualDyadicContactSum_tendsto
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (g : ℝ → ℝ)
    (hG : ContinuousOn (fun r : ℝ≥0 => g (canonicalResponseMap h hp z hz f L hf hh W r)) (Icc 0 T)) :
    Tendsto (actualDyadicContactSum h hp z hz f L hf hh W T g) atTop
      (𝓝 (g (-1)*canonicalCorrection h hp z hz f L hf hh W T)) := by
  let K := canonicalCorrection h hp z hz f L hf hh W
  have hK : 0≤K T := by
    have H := canonicalCorrection_monotone h hp z hz f L hf hh W (show (0:ℝ≥0)≤T from zero_le)
    rw [canonicalCorrection_initial] at H
    exact H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(K T+1)
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hbound⟩ := actualDyadicContactSum_error_bound
    h hp z hz f L hf hh W T g hG η hη
  have hcost : η*K T<ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)<K T+1)]
    nlinarith
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  exact (hbound n hn).trans_lt hcost

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
