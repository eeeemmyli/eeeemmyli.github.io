module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.StoppedLocalizationTerminal
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedIntegralConvergence
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceTransportHelpers
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ProjectedCoefficients

/-! Actual projected source-noise upper localization. EVERY stochastic
profile hypothesis is produced from the actual global reflected response.
The constant is fixed-parameter and independent of the horizon/upper level. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actual_upper_localization_integrals (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    ∃ C : ℝ,0<C ∧ ∀ (T : ℝ≥0) (m : ℕ),
      let M : ℝ := lampertiChart p 0+(m:ℝ)+1;
      let τ : C(ℝ≥0,ℝ) → ℝ≥0∞ := canonicalEqualityHit h hp (lampertiChart p v.val)
        (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh M;
      let H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ :=
        (fun t W => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (sourceProjection (inverseChart p (canonicalResponseMap h hp (lampertiChart p v.val)
            (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W t.val)))/(p.N:ℝ)));
      ∃ I J : Lp ℝ 2 pathLaw,
        TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicSum T n (fun _ => ∞) H)
          atTop (fun W : C(ℝ≥0,ℝ) => I W) ∧
        TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicSum T n τ H)
          atTop (fun W : C(ℝ≥0,ℝ) => J W) ∧
        ‖I-J‖^2≤C^2*(T:ℝ)*pathLaw.real {W : C(ℝ≥0,ℝ) | τ W≤(T:ℝ≥0∞)} := by
  obtain ⟨C,hC,hBound⟩ := actual_projected_noise_upper p
  obtain ⟨A,hA⟩ := actual_projected_noise_lipschitz p
  let G : ℝ → ℝ := fun y => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
    (sourceProjection (inverseChart p y))/(p.N:ℝ))
  have hG : Continuous G := hA.continuous.comp (inverseChart_continuous p)
  refine ⟨C,hC,?_⟩
  intro T m
  dsimp only
  let M : ℝ := lampertiChart p 0+(m:ℝ)+1
  let τ : C(ℝ≥0,ℝ) → ℝ≥0∞ := canonicalEqualityHit h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh M
  let H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ := fun t W => G
    (canonicalResponseMap h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
      (transformedDriftMap p) L hf hh W t.val)
  have hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t) := fun t =>
    hG.measurable.comp (canonicalResponse_measurable_natural h hp _ _ _ L hf hh t.val)
  have hcont : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,Continuous (fun t : Icc 0 T => H t W) := by
    apply Filter.Eventually.of_forall
    intro W
    exact hG.comp ((canonicalResponseMap h hp _ _ _ L hf hh W).continuous.comp continuous_subtype_val)
  have hb : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C := by
    apply Filter.Eventually.of_forall
    intro W t
    change |Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
      (sourceProjection (inverseChart p (canonicalResponseMap h hp _ _ _ L hf hh W t.val)))/(p.N:ℝ))|≤C
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hBound _
  have hτ : IsStoppingTime actualBrownianNatural τ := by
    apply canonicalEqualityHit_isStoppingTime
    have hz := (generic_source_initial_chart_bounds p v).2
    dsimp only [M]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let I : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T (fun _ => ∞)
    actual_infinite_time_isStoppingTime H hHN hcont C hC.le hb
  let J : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC.le hb
  refine ⟨I,J,?_,?_,?_⟩
  · exact actualRawStoppedDyadicSum_tendstoInMeasure T (fun _ => ∞)
      actual_infinite_time_isStoppingTime H hHN hcont C hC.le hb
  · exact actualRawStoppedDyadicSum_tendstoInMeasure T τ hτ H hHN hcont C hC.le hb
  · exact actual_raw_localization_terminal_cost T τ hτ H hHN hcont C hC.le hb

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
