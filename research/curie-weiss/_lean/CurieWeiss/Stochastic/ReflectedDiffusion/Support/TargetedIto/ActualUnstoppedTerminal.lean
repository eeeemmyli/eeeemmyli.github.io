module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UpperNoiseProfileData
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualUpperLocalizationIntegrals
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActualUpperHitTails

/-! Actual global fixed-time source identity by removing upper localization.
The infinity terminal class is chosen ONCE from PROVED unique L2 construction.
Every independently obtained infinity witness is proved equal to it. Local
Ito integrals are identified by the SAME raw strict finite sums. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actual_unstopped_terminal_source_identity (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 pathLaw,Integrable (fun W : ContinuousPath => I W) pathLaw ∧
      (∫ W : ContinuousPath,I W ∂pathLaw)=0 ∧
      Tendsto (fun n : ℕ => eLpNorm (fun W : ContinuousPath =>
        actualRawStoppedDyadicSum T n (fun _ => ∞) (upperNoiseProfile p v h hp L hf hh T) W-I W) 2 pathLaw)
        atTop (𝓝 (0:ℝ≥0∞)) ∧
      ∀ᵐ W : ContinuousPath ∂pathLaw,
        upperCanonicalPhysical p v h hp L hf hh W T=v.val+
          (∫ r in (0:ℝ)..(T:ℝ),extendedDrift p (upperCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)))+
          Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))*
            canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
              (transformedDriftMap p) L hf hh W T+I W := by
  classical
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  letI : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  let H := upperNoiseProfile p v h hp L hf hh T
  obtain ⟨C0,hC0,hHN,hCont,hB⟩ := upperNoiseProfile_data p v h hp L hf hh T
  have hc : ∀ᵐ W : ContinuousPath ∂pathLaw,Continuous (fun t : Icc 0 T => H t W) :=
    Filter.Eventually.of_forall hCont
  have hb : ∀ᵐ W : ContinuousPath ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C0 :=
    Filter.Eventually.of_forall hB
  let I : Lp ℝ 2 pathLaw := actualRawStoppedIntegralLp T (fun _ => ∞)
    actual_infinite_time_isStoppingTime H hHN hc C0 hC0.le hb
  have hInf := actualRawStoppedDyadicSum_tendstoInMeasure T (fun _ => ∞)
    actual_infinite_time_isStoppingTime H hHN hc C0 hC0.le hb
  have hNorm := actual_raw_terminal_norm_error T (fun _ => ∞)
    actual_infinite_time_isStoppingTime H hHN hc C0 hC0.le hb
  let τ : ℕ → ContinuousPath → ℝ≥0∞ := fun m => canonicalEqualityHit h hp (lampertiChart p v.val)
    (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh (lampertiChart p 0+(m:ℝ)+1)
  let θ : ℕ → ContinuousPath → ℝ≥0 := fun m W => boundedStopClock (τ m W) T
  let X := upperCanonicalPhysical p v h hp L hf hh
  let K := canonicalCorrection h hp (lampertiChart p v.val) (generic_source_initial_chart_bounds p v).1
    (transformedDriftMap p) L hf hh
  let σ : ℝ := Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (-1)/(p.N:ℝ))
  let Rinf : ContinuousPath → ℝ := fun W => X W T-v.val-
    (∫ r in (0:ℝ)..(T:ℝ),extendedDrift p (X W (Real.toNNReal r)))-σ*K W T
  let Rm : ℕ → ContinuousPath → ℝ := fun m W => X W (θ m W)-v.val-
    (∫ r in (0:ℝ)..(θ m W:ℝ),extendedDrift p (X W (Real.toNNReal r)))-σ*K W (θ m W)
  let Hraw : Icc 0 T → ContinuousPath → ℝ := fun t W => Real.sqrt
    (2*CurieWeiss.exactAmplitude p.N (beta p)
      (sourceProjection (inverseChart p (canonicalResponseMap h hp (lampertiChart p v.val)
        (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh W t.val)))/(p.N:ℝ))
  have hH : Hraw=H := by
    funext t W
    change _=extendedSigma p (inverseChart p (canonicalResponseMap h hp _ _ _ L hf hh W t.val))
    unfold extendedSigma
    rw [generic_projection_eq_sourceProjection]
  obtain ⟨C,hC,hLoc⟩ := actual_upper_localization_integrals p v h hp L hf hh
  have hFamily (m : ℕ) : ∃ J : Lp ℝ 2 pathLaw,
      ‖I-J‖^2≤C^2*(T:ℝ)*pathLaw.real {W : ContinuousPath | τ m W≤(T:ℝ≥0∞)} ∧
      Rm m=ᵐ[pathLaw](fun W : ContinuousPath => J W) := by
    obtain ⟨A,B,hA,hBs,hCost⟩ := hLoc T m
    change TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicSum T n (fun _ => ∞) Hraw)
      atTop (fun W : ContinuousPath => A W) at hA
    change TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicSum T n (τ m) Hraw)
      atTop (fun W : ContinuousPath => B W) at hBs
    rw [hH] at hA hBs
    have hAI : A=I := Lp.ext (tendstoInMeasure_ae_unique hA hInf)
    obtain ⟨J,hJInt,hJMean,hJConv,hIto⟩ := actual_upper_localized_Ito p v h hp L hf hh T m
    change TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicSum T n (τ m) H)
      atTop (fun W : ContinuousPath => J W) at hJConv
    have hBJ : B=J := Lp.ext (tendstoInMeasure_ae_unique hBs hJConv)
    refine ⟨J,?_,?_⟩
    · simpa only [hAI,hBJ] using hCost
    · filter_upwards [hIto] with W hW
      change X W (θ m W)-v.val-
        (∫ r in (0:ℝ)..(θ m W:ℝ),extendedDrift p (X W (Real.toNNReal r)))-σ*K W (θ m W)=J W
      linarith [hW]
  choose J hJCost hJAE using hFamily
  have hBoundLimit : Tendsto (fun m : ℕ => C^2*(T:ℝ)*pathLaw.real
      {W : ContinuousPath | τ m W≤(T:ℝ≥0∞)}) atTop (𝓝 (0:ℝ)) := by
    have H0 := actual_upper_hit_probability_tendsto_zero p v h hp L hf hh T
    simpa only [mul_zero] using (tendsto_const_nhds (x := C^2*(T:ℝ))).mul H0
  have hSq : Tendsto (fun m : ℕ => ‖I-J m‖^2) atTop (𝓝 (0:ℝ)) :=
    squeeze_zero (fun _ => sq_nonneg _) hJCost hBoundLimit
  have hJLp : Tendsto J atTop (𝓝 I) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hSq.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with m hm
    rw [dist_eq_norm,norm_sub_rev]
    nlinarith [norm_nonneg (I-J m)]
  have hJMeasure := tendstoInMeasure_of_tendsto_Lp hJLp
  have hAll : ∀ᵐ W : ContinuousPath ∂pathLaw,∀ m : ℕ,Rm m W=J m W := ae_all_iff.mpr hJAE
  have hPathLimit : ∀ᵐ W : ContinuousPath ∂pathLaw,
      Tendsto (fun m : ℕ => J m W) atTop (𝓝 (Rinf W)) := by
    filter_upwards [hAll] with W hW
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => Rinf W) atTop (𝓝 (Rinf W))).congr'
    filter_upwards [actual_upper_hits_eventually_after p v h hp L hf hh W T] with m hm
    have hClock : θ m W=T := boundedStopClock_before (τ m W) T hm.le
    have he := hW m
    simpa only [Rm,Rinf,hClock] using he
  have hJPathMeasure := tendstoInMeasure_of_tendsto_ae (fun m => Lp.aestronglyMeasurable (J m)) hPathLimit
  have hRI : Rinf=ᵐ[pathLaw](fun W : ContinuousPath => I W) :=
    tendstoInMeasure_ae_unique hJPathMeasure hJMeasure
  refine ⟨I,actualRawStoppedIntegralLp_integrable T (fun _ => ∞)
    actual_infinite_time_isStoppingTime H hHN hc C0 hC0.le hb,
    actualRawStoppedIntegralLp_mean_zero T (fun _ => ∞)
      actual_infinite_time_isStoppingTime H hHN hc C0 hC0.le hb,hNorm,?_⟩
  filter_upwards [hRI] with W hW
  dsimp only [Rinf] at hW
  linarith [hW]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
