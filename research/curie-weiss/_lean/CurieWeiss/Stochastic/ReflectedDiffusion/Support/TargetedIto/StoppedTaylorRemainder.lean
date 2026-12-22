module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActiveCellCollar
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UniformTaylor
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ResponseQuadraticAlgebra

/-! Actual strict-stopped Taylor remainder. The denominator 1+Q is always
positive. All bounds are pathwise for fixed parameters and observed path;
there is no assumed expectation of the regulator or uniform random modulus. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualStoppedTaylorRemainder
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (F : ℝ → ℝ) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
    F (canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n))-
    F (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)-
    deriv F (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)*
      (canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)-
    deriv (deriv F) (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)*
      (canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)^2/2
    else 0

private theorem actualStoppedTaylorRemainder_eventual_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (F : ℝ → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hF : ∀ r∈Icc (-1-ρ) (b+ρ),ContDiffAt ℝ 2 F r)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, |actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T n|≤
      ε*actualDyadicResponseSquareSum h hp z hz f L hf hh W T n := by
  let Z := canonicalResponseMap h hp z hz f L hf hh W
  obtain ⟨δ,hδ,hTaylor⟩ := ambient_C2_uniform_taylor_error F (-1-ρ) (b+ρ) hF ε hε
  have hu := CompactSpace.uniformContinuous_of_continuous
    (Z.continuous.comp (continuous_subtype_val : Continuous (fun r : Icc (0:ℝ≥0) T => r.val)))
  obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  filter_upwards [canonical_active_dyadic_collar_eventually h hp z hz f L hf hh b hzb W T ρ hρ,
    (actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hη)] with n hcollar hn
  unfold actualStoppedTaylorRemainder actualDyadicResponseSquareSum
  calc
    _ ≤ ∑ i : Fin (2^n), |if ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
      F (Z ((dyadicLeft T n i).val+dyadicStepWidth T n))-F (Z (dyadicLeft T n i).val)-
      deriv F (Z (dyadicLeft T n i).val)*(Z ((dyadicLeft T n i).val+dyadicStepWidth T n)-Z (dyadicLeft T n i).val)-
      deriv (deriv F) (Z (dyadicLeft T n i).val)*(Z ((dyadicLeft T n i).val+dyadicStepWidth T n)-Z (dyadicLeft T n i).val)^2/2 else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2^n),ε*(Z ((dyadicLeft T n i).val+dyadicStepWidth T n)-Z (dyadicLeft T n i).val)^2 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · have hx := hcollar i hi (dyadicLeft T n i).val ⟨le_rfl,le_add_of_nonneg_right zero_le⟩
        have hy := hcollar i hi ((dyadicLeft T n i).val+dyadicStepWidth T n) ⟨le_add_of_nonneg_right zero_le,le_rfl⟩
        have hr := actual_dyadic_right_endpoint_le T n i
        have hd : dist (⟨(dyadicLeft T n i).val+dyadicStepWidth T n,zero_le,hr⟩ : Icc (0:ℝ≥0) T)
            (dyadicLeft T n i)<η := by
          change |((dyadicLeft T n i).val+dyadicStepWidth T n:ℝ≥0)-( (dyadicLeft T n i).val:ℝ)|<η
          rw [NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (dyadicStepWidth T n).coe_nonneg]
          exact hn
        have H := hmod hd
        change dist (Z ((dyadicLeft T n i).val+dyadicStepWidth T n)) (Z (dyadicLeft T n i).val)<δ at H
        rw [Real.dist_eq] at H
        have HB := hTaylor _ ⟨hx.1.le,hx.2.le⟩ _ ⟨hy.1.le,hy.2.le⟩ H
        exact HB.trans (by nlinarith [sq_nonneg (Z ((dyadicLeft T n i).val+dyadicStepWidth T n)-Z (dyadicLeft T n i).val)])
      · simp only [abs_zero]
        exact mul_nonneg hε.le (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

private theorem actualStoppedTaylorRemainder_normalized_tendsto_zero
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (F : ℝ → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hF : ∀ r∈Icc (-1-ρ) (b+ρ),ContDiffAt ℝ 2 F r)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    Tendsto (fun n => actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T n/
      (1+actualDyadicResponseSquareSum h hp z hz f L hf hh W T n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0<ε/2 := by linarith
  filter_upwards [actualStoppedTaylorRemainder_eventual_bound h hp z hz f L hf hh b hzb F ρ hρ hF W T (ε/2) he] with n hn
  have hQ : 0≤actualDyadicResponseSquareSum h hp z hz f L hf hh W T n :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by linarith : 0<1+actualDyadicResponseSquareSum h hp z hz f L hf hh W T n)]
  apply (div_lt_iff₀ (by linarith : 0<1+actualDyadicResponseSquareSum h hp z hz f L hf hh W T n)).mpr
  nlinarith

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
