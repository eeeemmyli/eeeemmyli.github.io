module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualUpperLocalizedIto
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.StoppedLocalizationTerminal

/-! Produced ACTUAL global source profile and actual terminal norm error.
The profile is unmasked and continuous; no model/SDE identity is assumed. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def upperNoiseProfile (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    Icc 0 T → ContinuousPath → ℝ :=
  fun t W => extendedSigma p (upperCanonicalPhysical p v h hp L hf hh W t.val)

private theorem upperNoiseProfile_data (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    ∃ C : ℝ,0<C ∧
      (∀ t,Measurable[actualBrownianNatural t.val] (upperNoiseProfile p v h hp L hf hh T t)) ∧
      (∀ W : ContinuousPath,Continuous (fun t : Icc 0 T => upperNoiseProfile p v h hp L hf hh T t W)) ∧
      ∀ W : ContinuousPath,∀ t : Icc 0 T,|upperNoiseProfile p v h hp L hf hh T t W|≤C := by
  obtain ⟨C,hC,hB⟩ := actual_projected_noise_upper p
  obtain ⟨A,hA⟩ := generic_source_sigma_global_lipschitz p
  refine ⟨C,hC,?_,?_,?_⟩
  · intro t
    exact hA.continuous.measurable.comp ((inverseChart_continuous p).measurable.comp
      (canonicalResponse_measurable_natural h hp _ _ _ L hf hh t.val))
  · intro W
    exact hA.continuous.comp ((upperCanonicalPhysical p v h hp L hf hh W).continuous.comp continuous_subtype_val)
  · intro W t
    unfold upperNoiseProfile extendedSigma
    rw [generic_projection_eq_sourceProjection,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hB _

private theorem actual_raw_terminal_norm_error
    (T : ℝ≥0) (τ : ContinuousPath → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → ContinuousPath → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ W : ContinuousPath ∂pathLaw,Continuous (fun t : Icc 0 T => H t W))
    (C : ℝ) (hC : 0≤C)
    (hB : ∀ᵐ W : ContinuousPath ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C) :
    Tendsto (fun n : ℕ => eLpNorm (fun W : ContinuousPath => actualRawStoppedDyadicSum T n τ H W-
      actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hB W) 2 pathLaw) atTop (𝓝 (0:ℝ≥0∞)) := by
  let I : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hB
  let S : ℕ → Lp ℝ 2 pathLaw := fun n => actualRawStoppedDyadicStepLp T n τ hτ H hHN C hB
  have hL : Tendsto S atTop (𝓝 I) :=
    (actualRawStoppedIntegralLp_characterization T τ hτ H hHN hcont C hC hB).1
  have hEd : Tendsto (fun n : ℕ => edist (S n) I) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [edist_self] using hL.edist (tendsto_const_nhds (x := I))
  have he (n : ℕ) : eLpNorm (fun W : ContinuousPath => actualRawStoppedDyadicSum T n τ H W-I W) 2 pathLaw=edist (S n) I := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [actualRawStoppedDyadicStepLp_ae T n τ hτ H hHN C hB] with W hS
    change actualRawStoppedDyadicSum T n τ H W-I W=S n W-I W
    rw [hS]
  change Tendsto (fun n : ℕ => eLpNorm
    (fun W : ContinuousPath => actualRawStoppedDyadicSum T n τ H W-I W) 2 pathLaw)
    atTop (𝓝 (0:ℝ≥0∞))
  simpa only [he] using hEd

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
