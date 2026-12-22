module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedOwnZeroStoppedSourceBridge
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedSourceMFPT
import CurieWeiss.Stochastic.CTMC.Certified.JumpMeanEqualsGreen
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenQ24
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenQ25
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.UniformGreenComparisonAndSmallSignal
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.GreenEventualLowerBounds
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.PhysicalGreenBarrierComparison
import CurieWeiss.Hybrid.Frozen.DeterministicCloseout.QuarticPathExample

                                                                            
                                                                         
                                                                          
                                                                          
                                                                    
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section


private theorem actual_global_first_hit_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I) :
    Measurable (fun ω : Ω => firstZeroHit (X ω)) ∧
    (∀ᵐ ω : Ω ∂μ,firstZeroHit (X ω)≠∞) ∧
    Integrable (fun ω : Ω => (firstZeroHit (X ω)).toReal) μ ∧
    (∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ)=GD p i := by
  exact unstopped_source_original_first_hit_MFPT_without_unstopped_uniqueness
    μ F W hW p i X R I hSol

private theorem actual_global_uniform_comparison_and_small_signal :
    ∃ C c K0 : ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsUnstoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I →
      K0≤K p →
      0<(∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val) ∧ 0<(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-
        (p.N:ℝ)*(wellU p-wellF p)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-
        (p.N:ℝ)*CurieWeiss.limitingBarrierDifference (beta p) (s p)+
        beta p*CurieWeiss.phaseResidual (beta p) (s p)|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-(3/40:ℝ)*L p+
        (27/200:ℝ)*p.delta*L p+(3/8:ℝ)*p.delta^4|≤
          C*(p.delta^2*L p+p.delta^5+1/(p.N:ℝ)+Real.exp (-c*K p))) ∧
    ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
      (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
      (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
      (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
      (W X R I : ∀ n : ℕ,Ω n → ContinuousPath),
      (∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n)) →
      (∀ n : ℕ,IsUnstoppedSourceSolution (p n)
        (⟨position (p n) (i n).val,paper_initial_mem (p n) (i n)⟩ : SourceInitial)
        (μ n) (F n) (W n) (X n) (R n) (I n)) →
      Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n => K (p n)) atTop atTop →
      let ratio : ℕ → ℝ := fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n));
      (Tendsto (fun n => (1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ)) →
        Tendsto (fun n => Real.log (ratio n)/L (p n)) atTop (𝓝 (3/40:ℝ)) ∧
        (Tendsto (fun n => L (p n)) atTop (𝓝 (0:ℝ)) →
          Tendsto (fun n => (ratio n-1)/L (p n)) atTop (𝓝 (3/40:ℝ)))) ∧
      (Tendsto (fun n => K (p n)*L (p n)) atTop atTop →
        Tendsto (fun n => (1/((p n).N:ℝ)+Real.exp (-c*K (p n)))/L (p n)) atTop (𝓝 (0:ℝ))) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hUniform,hScalar,hSeq⟩ :=
    CurieWeiss.Hybrid.Deterministic.uniform_green_comparison_and_small_signal
  refine ⟨C,c,K0,hC,hc,hK0,?_,?_⟩
  · intro Ω inst μ instProb F W p i X R I hW hSol hLarge
    rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
      (actual_global_first_hit_mean μ F W hW p i X R I hSol).2.2.2]
    exact hUniform p i hLarge
  · intro p i Ω inst μ instProb F W X R I hW hSol hδ hK
    dsimp only
    have he (n : ℕ) : (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n)) = GJ (p n) (i n)/GD (p n) (i n) := by
      rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
        (actual_global_first_hit_mean (μ n) (F n) (W n) (hW n)
          (p n) (i n) (X n) (R n) (I n) (hSol n)).2.2.2]
    simpa only [he] using hSeq p i hδ hK

private theorem actual_global_q24 :
    ∃ C K0 : ℝ,0<C ∧ 1≤K0 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsUnstoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I →
      K0≤K p →
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-(3/40:ℝ)*L p|≤
        C*(p.delta*L p+p.delta^4+1/K p) ∧
      p.delta^4/L p=1/((p.N:ℝ)*p.delta) ∧
      1/((p.N:ℝ)*p.delta)=p.delta/K p := by
  obtain ⟨C,K0,hC,hK,hDet⟩ := CurieWeiss.Hybrid.Deterministic.green_q24
  refine ⟨C,K0,hC,hK,?_⟩
  intro Ω inst μ instProb F W p i X R I hW hSol hLarge
  rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
    (actual_global_first_hit_mean μ F W hW p i X R I hSol).2.2.2]
  exact hDet p i hLarge

private theorem actual_global_q25 :
    ∃ C K0 : ℝ,0<C ∧ 1≤K0 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W : Ω → ContinuousPath) (p : Parameters) (i : Initial p) (X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsUnstoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I →
      K0≤K p →
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p,
        (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))/L p-(3/40:ℝ)|≤
        C*(p.delta+p.delta^4/L p+1/(K p*L p))) ∧
    ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
    (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
    (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (W X R I : ∀ n : ℕ,Ω n → ContinuousPath)
    (hW : ∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n))
    (hSol : ∀ n : ℕ,IsUnstoppedSourceSolution (p n)
      (⟨position (p n) (i n).val,paper_initial_mem (p n) (i n)⟩ : SourceInitial)
      (μ n) (F n) (W n) (X n) (R n) (I n))
    (hδ : Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)))
    (hK : Tendsto (fun n => K (p n)) atTop atTop),
    let ratio : ℕ → ℝ := fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n));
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
  refine ⟨C,K0,hC,hK0,?_,?_⟩
  · intro Ω inst μ instProb F W p i X R I hW hSol hLarge
    rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
      (actual_global_first_hit_mean μ F W hW p i X R I hSol).2.2.2]
    exact hUniform p i hLarge
  · intro p i Ω inst μ instProb F W X R I hW hSol hδ hK
    dsimp only
    have he (n : ℕ) : (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
        (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
          ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n)) = GJ (p n) (i n)/GD (p n) (i n) := by
      rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
        (actual_global_first_hit_mean (μ n) (F n) (W n) (hW n)
          (p n) (i n) (X n) (R n) (I n) (hSol n)).2.2.2]
    simpa only [he] using hSeq p i hδ hK

private theorem actual_global_eventual_lower_bounds :
  ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
    (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
    (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (W X R I : ∀ n : ℕ,Ω n → ContinuousPath),
    (∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n)) →
    (∀ n : ℕ,IsUnstoppedSourceSolution (p n) (⟨position (p n) (i n).val,paper_initial_mem (p n) (i n)⟩ : SourceInitial)
      (μ n) (F n) (W n) (X n) (R n) (I n)) →
    Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)) →
    Tendsto (fun n => K (p n)) atTop atTop →
    let ratio : ℕ → ℝ := fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n), (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n));
    ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,
      -ε≤Real.log (ratio n) ∧ 1-ε≤ratio n := by
  intro p i Ω inst μ instProb F W X R I hW hSol hδ hK
  dsimp only
  have he (n : ℕ) : (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
      (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
        ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n)) = GJ (p n) (i n)/GD (p n) (i n) := by
    rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
      (actual_global_first_hit_mean (μ n) (F n) (W n) (hW n)
        (p n) (i n) (X n) (R n) (I n) (hSol n)).2.2.2]
  simpa only [he] using CurieWeiss.Hybrid.Deterministic.green_eventual_lower_bounds p i hδ hK

private theorem actual_global_physical_barrier_log_comparison :
  ∃ C c K0 : ℝ,0<C ∧ 0<c ∧ 1≤K0 ∧
  ∀ p : Parameters,K0≤K p →
    (∃! r : ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh p.N (beta p) r=r) ∧
    ∀ r : ℝ,0<r → r<1 → CurieWeiss.effectiveTanh p.N (beta p) r=r →
    ∀ (i : Initial p) {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (W X R I : Ω → ContinuousPath),
      IsFilteredBrownian μ F W →
      IsUnstoppedSourceSolution p (⟨position p i.val,paper_initial_mem p i⟩ : SourceInitial) μ F W X R I →
      0<(∫ ω : CurieWeiss.Stochastic.CTMC.Sample p, (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val) ∧ 0<(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ) ∧
      |Real.log ((∫ ω : CurieWeiss.Stochastic.CTMC.Sample p, (CurieWeiss.Stochastic.CTMC.firstHittingTime p ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw p i.val)/(∫ ω : Ω,(firstZeroHit (X ω)).toReal ∂μ))-(p.N:ℝ)*
        (CurieWeiss.exactPotential p.N (beta p) r-wellF p)+
        Real.log (Real.cosh (beta p*s p))|≤C*(1/(p.N:ℝ)+Real.exp (-c*K p)) := by
  obtain ⟨C,c,K0,hC,hc,hK0,hDet⟩ :=
    CurieWeiss.Hybrid.Deterministic.physical_green_barrier_comparison
  refine ⟨C,c,K0,hC,hc,hK0,?_⟩
  intro p hLarge
  obtain ⟨hUnique,hComp⟩ := hDet p hLarge
  refine ⟨hUnique,?_⟩
  intro r hr0 hr1 hRoot i Ω inst μ instProb F W X R I hW hSol
  rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
    (actual_global_first_hit_mean μ F W hW p i X R I hSol).2.2.2]
  exact hComp r hr0 hr1 hRoot i

private theorem actual_global_quartic_path_example :
  (∃ p : ℕ → Parameters,
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop ∧
    ∀ n : ℕ,(p n).delta=Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) ∧
  ∀ (p : ℕ → Parameters) (i : ∀ n : ℕ,Initial (p n))
    (Ω : ℕ → Type*) [∀ n : ℕ,MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ,Measure (Ω n)) [∀ n : ℕ,IsProbabilityMeasure (μ n)]
    (F : ∀ n : ℕ,Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω n)))
    (W X R I : ∀ n : ℕ,Ω n → ContinuousPath),
    (∀ n : ℕ,IsFilteredBrownian (μ n) (F n) (W n)) →
    (∀ n : ℕ,IsUnstoppedSourceSolution (p n) (⟨position (p n) (i n).val,paper_initial_mem (p n) (i n)⟩ : SourceInitial)
      (μ n) (F n) (W n) (X n) (R n) (I n)) →
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop →
    (∀ n : ℕ,(p n).delta=Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) →
    (∀ᶠ n in atTop,∃ r : ℝ,0<r ∧ r<1 ∧ CurieWeiss.effectiveTanh (p n).N (beta (p n)) r=r) ∧
    ∀ r : ℕ → ℝ,
      (∀ᶠ n in atTop,0<r n ∧ r n<1 ∧ CurieWeiss.effectiveTanh (p n).N (beta (p n)) (r n)=r n) →
      Tendsto (fun n => (CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n))/(p n).delta^5)
        atTop (𝓝 (63/40:ℝ)) ∧
      Tendsto (fun n => (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n), (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n))) atTop (𝓝 (1:ℝ)) := by
  obtain ⟨hExists,hExample⟩ := CurieWeiss.Hybrid.Deterministic.quartic_path_example
  refine ⟨hExists,?_⟩
  intro p i Ω inst μ instProb F W X R I hW hSol hN hQuartic
  have he (n : ℕ) : (∫ ω : CurieWeiss.Stochastic.CTMC.Sample (p n),
      (CurieWeiss.Stochastic.CTMC.firstHittingTime (p n) ω).toReal
        ∂CurieWeiss.Stochastic.CTMC.sampleLaw (p n) (i n).val)/(∫ ω : Ω n,(firstZeroHit (X n ω)).toReal ∂(μ n)) = GJ (p n) (i n)/GD (p n) (i n) := by
    rw [CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ,
      (actual_global_first_hit_mean (μ n) (F n) (W n) (hW n)
        (p n) (i n) (X n) (R n) (I n) (hSol n)).2.2.2]
  simpa only [he] using hExample p i hN hQuartic
end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
