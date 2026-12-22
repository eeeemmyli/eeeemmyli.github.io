module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActiveContactCell

/-! Actual strict-stopped regulator error; only the active-cell physical
collar is used. The pathwise regulator total is not assumed integrable. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualStrictContactError
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (g : ℝ → ℝ) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
    (g (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)-g (-1))*
      (canonicalCorrection h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val)
    else 0

private theorem actualStrictContactError_eventual_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (g : ℝ → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hg : ContinuousOn g (Icc (-1-ρ) (b+ρ)))
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, |actualStrictContactError h hp z hz f L hf hh b g W T n|≤
      ε*canonicalCorrection h hp z hz f L hf hh W T := by
  filter_upwards [actual_active_contact_cell_eventually h hp z hz f L hf hh b hzb g ρ hρ hg W T ε hε] with n hn
  let K := canonicalCorrection h hp z hz f L hf hh W
  have htel : (∑ i : Fin (2^n),(K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val))=K T := by
    rw [actual_dyadic_continuous_increment_sum,canonicalCorrection_initial,sub_zero]
  unfold actualStrictContactError
  calc
    _ ≤ ∑ i : Fin (2^n), |if ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
      (g (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)-g (-1))*
      (K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2^n), ε*(K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact hn i hi
      · simp only [abs_zero]
        exact mul_nonneg hε.le (sub_nonneg.mpr
          (canonicalCorrection_monotone h hp z hz f L hf hh W (le_add_of_nonneg_right zero_le)))
    _ = ε*K T := by rw [←Finset.mul_sum,htel]

private theorem actualStrictContactError_tendsto_zero
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (g : ℝ → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hg : ContinuousOn g (Icc (-1-ρ) (b+ρ)))
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    Tendsto (actualStrictContactError h hp z hz f L hf hh b g W T) atTop (𝓝 0) := by
  let K := canonicalCorrection h hp z hz f L hf hh W
  have hK : 0≤K T := by
    have H := canonicalCorrection_monotone h hp z hz f L hf hh W (show (0:ℝ≥0)≤T from zero_le)
    rw [canonicalCorrection_initial] at H
    exact H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(K T+1)
  have hη : 0<η := by dsimp [η]; positivity
  have hcost : η*K T<ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)<K T+1)]
    nlinarith
  filter_upwards [actualStrictContactError_eventual_bound h hp z hz f L hf hh b hzb g ρ hρ hg W T η hη] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt hcost

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
