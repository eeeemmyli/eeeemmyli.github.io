module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedUpperClockGeometry
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedRandomClockL2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedClockAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockRegulatorL2
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GenericCells
noncomputable section

                                                                            
                                                                           
                                                                        
private theorem unstopped_source_upper_clock_regulator_pair_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) (T : ℝ≥0) :
    let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m;
    ∃ C : ℝ,0<C ∧ (∀ x : ℝ,|extendedDrift p x|≤C) ∧
      MemLp (fun ω => R ω (boundedClock (θ ω) T)) 2 μ ∧
      MemLp (fun ω => S ω (boundedClock (θ ω) T)) 2 μ ∧
      MemLp (fun ω => 2*C*(T:ℝ)+R ω (boundedClock (θ ω) T)+S ω (boundedClock (θ ω) T)) 2 μ := by
  dsimp only
  let θ : Ω → ℝ≥0∞ := fun ω => sourceUpperCommonClock (X ω) (Y ω) m
  have hGeom := unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m
  have hθ : IsStoppingTime F θ := hGeom.1
  obtain ⟨C,hC,hCB⟩ := generic_source_drift_global_bound p
  have hOne (A L U : Ω → ContinuousPath)
      (hA : IsUnstoppedSourceSolution p v μ F W A L U)
      (hRange : ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
        A ω (boundedClock (θ ω) t)∈Icc (-1:ℝ) ((m:ℝ)+1)) :
      MemLp (fun ω => L ω (boundedClock (θ ω) T)) 2 μ := by
    have hU := (generic_unstopped_source_random_clock_L2_mean μ F W hW p v A L U hA θ hθ T).1
    have hMeas := (generic_unstopped_source_random_clock_raw_adaptation μ F p v W A L U hA θ hθ T).2.1
    have hDom : MemLp (fun ω => ((m:ℝ)+2)+C*(T:ℝ)+|U ω (boundedClock (θ ω) T)|) 2 μ := by
      have hConst : MemLp (fun _ : Ω => ((m:ℝ)+2)+C*(T:ℝ)) 2 μ := memLp_const _
      have h := hConst.add hU.norm
      change MemLp (fun ω : Ω => (((m:ℝ)+2)+C*(T:ℝ))+‖U ω (boundedClock (θ ω) T)‖) 2 μ at h
      simpa only [Real.norm_eq_abs] using h
    apply hDom.mono' ((hMeas.mono (F.le T) le_rfl).aestronglyMeasurable)
    filter_upwards [hRange,hA.equation] with ω hRangeω hEq
    let q := boundedClock (θ ω) T
    have hqT : (q:ℝ)≤(T:ℝ) := by exact_mod_cast boundedStopClock_le (θ ω) T
    have hState : |A ω q-v.val|≤(m:ℝ)+2 := by
      have h := hRangeω T
      apply abs_le.mpr
      constructor <;> linarith [h.1,h.2,v.property.1,v.property.2,Nat.cast_nonneg (α := ℝ) m]
    have hDrift : |∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (A ω (Real.toNNReal r))|≤C*(T:ℝ) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := (q:ℝ))
        (f := fun r : ℝ => extendedDrift p (A ω (Real.toNNReal r))) (C := C)
        (fun r _ => by simpa only [Real.norm_eq_abs] using hCB (A ω (Real.toNNReal r)))
      have h' : |∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (A ω (Real.toNNReal r))|≤C*(q:ℝ) := by
        simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg q.coe_nonneg] using h
      exact h'.trans (mul_le_mul_of_nonneg_left hqT hC.le)
    have heq : L ω q=(A ω q-v.val)-
        (∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (A ω (Real.toNNReal r)))-U ω q := by
      have h := hEq q
      linarith [h]
    rw [Real.norm_eq_abs]
    change |L ω q|≤((m:ℝ)+2)+C*(T:ℝ)+|U ω q|
    rw [heq]
    calc
      _ ≤ |(A ω q-v.val)-(∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (A ω (Real.toNNReal r)))|+|U ω q| := abs_sub _ _
      _ ≤ |A ω q-v.val|+|∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (A ω (Real.toNNReal r))|+|U ω q| :=
        by
          have htriangle := abs_sub (A ω q-v.val)
            (∫ r in (0:ℝ)..(q:ℝ),extendedDrift p (A ω (Real.toNNReal r)))
          linarith
      _ ≤ ((m:ℝ)+2)+C*(T:ℝ)+|U ω q| := by linarith
  have hRL2 : MemLp (fun ω => R ω (boundedClock (θ ω) T)) 2 μ :=
    hOne X R I hX (hGeom.2.mono (fun ω hω t => (hω t).1))
  have hSL2 : MemLp (fun ω => S ω (boundedClock (θ ω) T)) 2 μ :=
    hOne Y S J hY (hGeom.2.mono (fun ω hω t => (hω t).2))
  refine ⟨C,hC,hCB,hRL2,hSL2,?_⟩
  exact ((memLp_const (2*C*(T:ℝ))).add hRL2).add hSL2

private theorem unstopped_source_upper_clock_difference_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) :
    ∀ᵐ ω : Ω ∂μ,∀ T : ℝ≥0,
      |X ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) T)-
        Y ω (boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) T)|≤(m:ℝ)+2 := by
  filter_upwards [(unstopped_source_upper_clock_geometry μ F p v W X R I Y S J hX hY m).2]
    with ω hω
  intro T
  have h := hω T
  apply abs_le.mpr
  constructor <;> linarith [h.1.1,h.1.2,h.2.1,h.2.2]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
