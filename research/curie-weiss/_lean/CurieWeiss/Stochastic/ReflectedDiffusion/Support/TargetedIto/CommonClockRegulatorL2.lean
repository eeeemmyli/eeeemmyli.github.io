module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceRandomClockL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedContinuousAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericProjectedCoefficients
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GenericCells
noncomputable section

                                                                         
                                                                         
                                                                            
private theorem generic_source_drift_global_bound (p : Parameters) :
    ∃ C : ℝ,0<C ∧ ∀ x : ℝ,|extendedDrift p x|≤C := by
  obtain ⟨C,hC,hbound⟩ := actual_projected_drift_upper p
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [extendedDrift,generic_projection_eq_sourceProjection] using hbound x

private theorem stopped_source_regulator_random_clock_bound
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (C : ℝ) (hC : 0≤C) (hCB : ∀ x : ℝ,|extendedDrift p x|≤C)
    (theta : Ω → ℝ≥0∞) (T : ℝ≥0) :
    ∀ᵐ ω : Ω ∂μ,
      0≤R ω (boundedClock (theta ω) T) ∧
      |R ω (boundedClock (theta ω) T)|≤
        1+C*(T:ℝ)+|I ω (boundedClock (theta ω) T)| := by
  filter_upwards [hSol.equation,hSol.physical,hSol.regulatorInitial,hSol.regulatorMonotone]
    with ω hEq hPhys hR0 hRmono
  let q := boundedClock (theta ω) T
  let b := boundedClock (firstZeroHit (X ω)) q
  have hbq : b≤q := boundedStopClock_le _ _
  have hqT : q≤T := boundedStopClock_le _ _
  have hbT : (b:ℝ)≤(T:ℝ) := by exact_mod_cast hbq.trans hqT
  have hstate : |X ω q-v.val|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith [(hPhys q).1,(hPhys q).2,v.property.1,v.property.2]
  have hA : |∫ r in (0:ℝ)..(b:ℝ),extendedDrift p (X ω (Real.toNNReal r))|≤C*(T:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (b:ℝ))
      (f := fun r : ℝ => extendedDrift p (X ω (Real.toNNReal r)))
      (C := C) (fun r _ => by simpa only [Real.norm_eq_abs] using hCB (X ω (Real.toNNReal r)))
    have h' : |∫ r in (0:ℝ)..(b:ℝ),extendedDrift p (X ω (Real.toNNReal r))|≤C*(b:ℝ) := by
      simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg b.coe_nonneg] using h
    exact h'.trans (mul_le_mul_of_nonneg_left hbT hC)
  have heq : R ω q=(X ω q-v.val)-
      (∫ r in (0:ℝ)..(b:ℝ),extendedDrift p (X ω (Real.toNNReal r)))-I ω q := by
    have h := hEq q
    change X ω q=v.val+(∫ r in (0:ℝ)..(b:ℝ),_)+I ω q+R ω q at h
    linarith [h]
  have hRnonneg : 0≤R ω q := by
    simpa only [hR0] using hRmono (show (0:ℝ≥0)≤q from zero_le)
  refine ⟨hRnonneg,?_⟩
  change |R ω q|≤1+C*(T:ℝ)+|I ω q|
  rw [heq]
  calc
    _ ≤ |(X ω q-v.val)-(∫ r in (0:ℝ)..(b:ℝ),extendedDrift p (X ω (Real.toNNReal r)))|+|I ω q| := abs_sub _ _
    _ ≤ |X ω q-v.val|+|∫ r in (0:ℝ)..(b:ℝ),extendedDrift p (X ω (Real.toNNReal r))|+|I ω q| :=
      by
        have htriangle := abs_sub (X ω q-v.val)
          (∫ r in (0:ℝ)..(b:ℝ),extendedDrift p (X ω (Real.toNNReal r)))
        linarith
    _ ≤ 1+C*(T:ℝ)+|I ω q| := by linarith

private theorem stopped_source_regulator_random_clock_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I : Ω → ContinuousPath)
    (hSol : IsStoppedSourceSolution p v μ F W X R I)
    (theta : Ω → ℝ≥0∞) (htheta : IsStoppingTime F theta) (T : ℝ≥0) :
    MemLp (fun ω => R ω (boundedClock (theta ω) T)) 2 μ := by
  obtain ⟨C,hC,hCB⟩ := generic_source_drift_global_bound p
  have hI := (generic_stopped_source_random_clock_L2_mean μ F W hW p v X R I hSol theta htheta T).1
  have hRmeas := (generic_stopped_source_random_clock_raw_adaptation μ F p v W X R I hSol theta htheta T).2.1
  have hRas : AEStronglyMeasurable (fun ω => R ω (boundedClock (theta ω) T)) μ :=
    ((hRmeas.mono (F.le T) le_rfl)).aestronglyMeasurable
  have hG : MemLp (fun ω => 1+C*(T:ℝ)+|I ω (boundedClock (theta ω) T)|) 2 μ := by
    have hConst : MemLp (fun _ : Ω => 1+C*(T:ℝ)) 2 μ := memLp_const _
    have h := hConst.add hI.norm
    change MemLp (fun ω : Ω => (1+C*(T:ℝ))+‖I ω (boundedClock (theta ω) T)‖) 2 μ at h
    simpa only [Real.norm_eq_abs] using h
  apply hG.mono' hRas
  filter_upwards [stopped_source_regulator_random_clock_bound p v μ F W X R I hSol C hC.le hCB theta T]
    with ω hω
  simpa only [Real.norm_eq_abs] using hω.2

private theorem stopped_source_pair_variation_envelope_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsStoppedSourceSolution p v μ F W X R I)
    (hY : IsStoppedSourceSolution p v μ F W Y S J) (T : ℝ≥0) :
    let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω));
    ∃ C : ℝ,0<C ∧ (∀ x : ℝ,|extendedDrift p x|≤C) ∧
      MemLp (fun ω => 2*C*(T:ℝ)+R ω (boundedClock (theta ω) T)+
        S ω (boundedClock (theta ω) T)) 2 μ := by
  dsimp only
  let theta : Ω → ℝ≥0∞ := fun ω => min (firstZeroHit (X ω)) (firstZeroHit (Y ω))
  have htheta : IsStoppingTime F theta :=
    (generic_firstZeroHit_isStoppingTime F X hX.adaptedX).min
      (generic_firstZeroHit_isStoppingTime F Y hY.adaptedX)
  obtain ⟨C,hC,hCB⟩ := generic_source_drift_global_bound p
  refine ⟨C,hC,hCB,?_⟩
  have hConst : MemLp (fun _ : Ω => 2*C*(T:ℝ)) 2 μ := memLp_const _
  exact (hConst.add (stopped_source_regulator_random_clock_L2 μ F W hW p v X R I hX theta htheta T)).add
    (stopped_source_regulator_random_clock_L2 μ F W hW p v Y S J hY theta htheta T)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
