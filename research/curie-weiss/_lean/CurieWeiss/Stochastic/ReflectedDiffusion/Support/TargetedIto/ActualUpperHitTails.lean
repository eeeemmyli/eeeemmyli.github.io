module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceTransportHelpers
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.MaximumProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual upper levels escape every finite observed continuous path.
Tail probabilities vanish by bounded convergence of genuine measurable
indicators, without an expected supremum or maximal inequality. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization
noncomputable section

private theorem actual_upper_hits_eventually_after (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) (T : ℝ≥0) :
    ∀ᶠ m : ℕ in atTop,(T:ℝ≥0∞)<canonicalEqualityHit h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh
      (lampertiChart p 0+(m:ℝ)+1) W := by
  let Z := canonicalResponseMap h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W
  let Y := driverRestriction T Z
  let A : ℝ := compactMaximum T Y
  have hZ (r : ℝ≥0) (hr : r≤T) : Z r≤A :=
    le_csSup (compactMaximum_bdd T Y) ⟨⟨r,zero_le,hr⟩,rfl⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (A-lampertiChart p 0)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hM : A<lampertiChart p 0+(m:ℝ)+1 := by
    have hNm : (N:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    linarith
  by_contra hn
  have hle : canonicalEqualityHit h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh
      (lampertiChart p 0+(m:ℝ)+1) W≤(T:ℝ≥0∞) := le_of_not_gt hn
  obtain ⟨r,hr,hval⟩ := (canonicalEqualityHit_le_iff h hp _ _ _ L hf hh _ W T).mp hle
  have H := hZ r hr
  change canonicalResponseMap h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W r≤A at H
  rw [hval] at H
  exact (not_lt_of_ge H) hM

private theorem actual_upper_hit_probability_tendsto_zero (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    Tendsto (fun m : ℕ => pathLaw.real {W : ContinuousPath |
      canonicalEqualityHit h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
        (transformedDriftMap p) L hf hh (lampertiChart p 0+(m:ℝ)+1) W≤(T:ℝ≥0∞)}) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  let τ : ℕ → ContinuousPath → ℝ≥0∞ := fun m => canonicalEqualityHit h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh (lampertiChart p 0+(m:ℝ)+1)
  let E : ℕ → Set ContinuousPath := fun m => {W | τ m W≤(T:ℝ≥0∞)}
  let F : ℕ → ContinuousPath → ℝ := fun m W => if W∈E m then 1 else 0
  have hτ (m : ℕ) : Measurable (τ m) := by
    apply canonicalEqualityHit_measurable
    have H := (generic_source_initial_chart_bounds p v).2
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_le (hτ m) measurable_const
  have hFm (m : ℕ) : Measurable (F m) := Measurable.ite (hE m) measurable_const measurable_const
  have hBound (m : ℕ) : ∀ᵐ W : ContinuousPath ∂pathLaw,‖F m W‖≤(1:ℝ) := by
    apply Filter.Eventually.of_forall
    intro W
    dsimp only [F]
    split_ifs <;> norm_num
  have hLim : ∀ᵐ W : ContinuousPath ∂pathLaw,Tendsto (fun m : ℕ => F m W) atTop (𝓝 (0:ℝ)) := by
    apply Filter.Eventually.of_forall
    intro W
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [actual_upper_hits_eventually_after p v h hp L hf hh W T] with m hm
    have hn : W∉E m := not_le.mpr hm
    simp only [F,if_neg hn]
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : ContinuousPath => (1:ℝ))
    (fun m => (hFm m).aestronglyMeasurable) (integrable_const (1:ℝ)) hBound hLim
  have he (m : ℕ) : (∫ W : ContinuousPath,F m W ∂pathLaw)=pathLaw.real (E m) := by
    have hEq : (fun W : ContinuousPath => F m W)=(E m).indicator (fun _ : ContinuousPath => (1:ℝ)) := by
      funext W
      by_cases hW : W∈E m <;> simp [F,hW]
    rw [hEq,integral_indicator (hE m),setIntegral_const]
    simp only [smul_eq_mul,mul_one]
  simpa only [he,integral_zero] using hDCT

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
