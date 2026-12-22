module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedSourceMFPT
import CurieWeiss.Stochastic.CTMC.Certified.JumpMeanEqualsGreen
import CurieWeiss.Stochastic.CTMC.Certified.HittingTimeIntegrable
import CurieWeiss.Hybrid.Frozen.JointGreenComparison
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenQ24
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenQ25
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.UniformGreenComparisonAndSmallSignal
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                            
                                                                             
                                                                        
                                                                           
                                                        
private def actualJumpMFPT (p : Parameters) (i : Initial p) : ℝ :=
  ∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
    (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
      ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val

private def actualDiffusionMFPT {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ContinuousPath) : ℝ :=
  ∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ

private theorem actualJumpMFPT_eq_GJ (p : Parameters) (i : Initial p) :
    actualJumpMFPT p i=GJ p i := CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ p i

private theorem actualDiffusionMFPT_eq_GD
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)
      μ F W X R I) : actualDiffusionMFPT μ X=GD p i :=
  (generic_stopped_source_actual_first_hit_MFPT μ F W hW p i X R I hSol).2.2.2

private theorem actual_MFPT_ratio_eq_Green_ratio
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial)
      μ F W X R I) :
    actualJumpMFPT p i/actualDiffusionMFPT μ X=GJ p i/GD p i := by
  rw [actualJumpMFPT_eq_GJ,actualDiffusionMFPT_eq_GD μ F W hW p i X R I hSol]

private theorem actual_MFPT_uniform_log_comparison :
    ∃ C c K0 : ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I →
      K0≤K p →
      0<actualJumpMFPT p i ∧ 0<actualDiffusionMFPT μ X ∧
      |Real.log (actualJumpMFPT p i/actualDiffusionMFPT μ X)-
        (p.N:ℝ)*(wellU p-wellF p)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) ∧
      |Real.log (actualJumpMFPT p i/actualDiffusionMFPT μ X)-
        (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p)+
        beta p*CurieWeiss.phaseResidual (beta p) (s p)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨C,c,K0,hC,hc,hK,hDet⟩ := CurieWeiss.Hybrid.hybrid_joint_green_comparison
  refine ⟨C,c,K0,hC,hc,hK,?_⟩
  intro Ω inst μ instProb F W p i X R I hW hSol hLarge
  rw [actualJumpMFPT_eq_GJ,actualDiffusionMFPT_eq_GD μ F W hW p i X R I hSol]
  exact hDet p i hLarge

private theorem actual_MFPT_q24 :
    ∃ C K0 : ℝ,0<C ∧ 1≤K0 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsStoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I →
      K0≤K p →
      |Real.log (actualJumpMFPT p i/actualDiffusionMFPT μ X)-(3/40:ℝ)*L p|≤
        C*(p.delta*L p+p.delta^4+1/K p) ∧
      p.delta^4/L p=1/((p.N:ℝ)*p.delta) ∧
      1/((p.N:ℝ)*p.delta)=p.delta/K p := by
  obtain ⟨C,K0,hC,hK,hDet⟩ := CurieWeiss.Hybrid.Deterministic.green_q24
  refine ⟨C,K0,hC,hK,?_⟩
  intro Ω inst μ instProb F W p i X R I hW hSol hLarge
  rw [actual_MFPT_ratio_eq_Green_ratio μ F W hW p i X R I hSol]
  exact hDet p i hLarge

/-! Full original Q25 three regimes transferred to actual processes. Sample
spaces, probability laws and full supplied filtrations may vary with n. -/
private theorem actual_MFPT_three_crossover_regimes
    (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
    (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
    (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (W X R I : ∀ n : ℕ,Ω n → ContinuousPath)
    (hW : ∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n))
    (hSol : ∀ n : ℕ,IsStoppedSourceSolution (p n)
      (⟨position (p n) (i n).val,paper_initial_mem (p n) (i n)⟩ : SourceInitial)
      (μ n) (F n) (W n) (X n) (R n) (I n))
    (hδ : Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)))
    (hK : Tendsto (fun n => K (p n)) atTop atTop) :
    let ratio : ℕ → ℝ := fun n => actualJumpMFPT (p n) (i n)/actualDiffusionMFPT (μ n) (X n);
    (Tendsto (fun n => L (p n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n => Real.log (ratio n)) atTop (𝓝 (0:ℝ)) ∧
      Tendsto ratio atTop (𝓝 (1:ℝ))) ∧
    (∀ ell : ℝ,0<ell → Tendsto (fun n => L (p n)) atTop (𝓝 ell) →
      Tendsto (fun n => Real.log (ratio n)) atTop (𝓝 ((3/40:ℝ)*ell)) ∧
      Tendsto ratio atTop (𝓝 (Real.exp ((3/40:ℝ)*ell)))) ∧
    (Tendsto (fun n => L (p n)) atTop atTop →
      Tendsto (fun n => Real.log (ratio n)/L (p n)) atTop (𝓝 (3/40:ℝ)) ∧
      Tendsto (fun n => Real.log (ratio n)) atTop atTop ∧
      Tendsto ratio atTop atTop) := by
  obtain ⟨C,K0,hC,hK0,hUniform,hSeq⟩ := CurieWeiss.Hybrid.Deterministic.green_q25
  have he (n : ℕ) : actualJumpMFPT (p n) (i n)/actualDiffusionMFPT (μ n) (X n)=
      GJ (p n) (i n)/GD (p n) (i n) :=
    actual_MFPT_ratio_eq_Green_ratio (μ n) (F n) (W n) (hW n) (p n) (i n) (X n) (R n) (I n) (hSol n)
  dsimp only
  simpa only [he] using hSeq p i hδ hK

/-! The first small-signal coefficient requires the SAME stronger error/L
condition as the certified deterministic theorem; the three ratio limits
alone do not remove this hypothesis. -/
private theorem actual_MFPT_small_signal_transfer :
    ∃ c : ℝ,0<c ∧
    ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
      (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
      (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
      (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
      (W X R I : ∀ n : ℕ,Ω n → ContinuousPath),
      (∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n)) →
      (∀ n : ℕ,IsStoppedSourceSolution (p n)
        (⟨position (p n) (i n).val,paper_initial_mem (p n) (i n)⟩ : SourceInitial)
        (μ n) (F n) (W n) (X n) (R n) (I n)) →
      Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n => K (p n)) atTop atTop →
      let ratio : ℕ → ℝ := fun n => actualJumpMFPT (p n) (i n)/actualDiffusionMFPT (μ n) (X n);
      (Tendsto (fun n => (1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ)) →
        Tendsto (fun n => Real.log (ratio n)/L (p n)) atTop (𝓝 (3/40:ℝ)) ∧
        (Tendsto (fun n => L (p n)) atTop (𝓝 (0:ℝ)) →
          Tendsto (fun n => (ratio n-1)/L (p n)) atTop (𝓝 (3/40:ℝ)))) ∧
      (Tendsto (fun n => K (p n)*L (p n)) atTop atTop →
        Tendsto (fun n => (1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ))) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hUniform,hScalar,hSeq⟩ :=
    CurieWeiss.Hybrid.Deterministic.uniform_green_comparison_and_small_signal
  refine ⟨c,hc,?_⟩
  intro p i Ω inst μ instProb F W X R I hW hSol hδ hK
  dsimp only
  have he (n : ℕ) : actualJumpMFPT (p n) (i n)/actualDiffusionMFPT (μ n) (X n)=
      GJ (p n) (i n)/GD (p n) (i n) :=
    actual_MFPT_ratio_eq_Green_ratio (μ n) (F n) (W n) (hW n) (p n) (i n) (X n) (R n) (I n) (hSol n)
  simpa only [he] using hSeq p i hδ hK

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
