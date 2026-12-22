module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourcePostHitConstancy
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericProjectedCoefficients
set_option autoImplicit false
open Set MeasureTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                         
                                                                         
                                                                             
private theorem source_common_hit_clock_before_each
    (X Y : ContinuousPath) (T : ℝ≥0) :
    let q := boundedClock (min (firstZeroHit X) (firstZeroHit Y)) T;
    boundedClock (firstZeroHit X) q=q ∧ boundedClock (firstZeroHit Y) q=q := by
  dsimp only
  let q := boundedClock (min (firstZeroHit X) (firstZeroHit Y)) T
  have hq : (q:ℝ≥0∞)≤min (firstZeroHit X) (firstZeroHit Y) := by
    change (boundedStopClock (min (firstZeroHit X) (firstZeroHit Y)) T:ℝ≥0∞)≤_
    rw [boundedStopClock_coe]
    exact min_le_right _ _
  constructor
  · exact boundedStopClock_before (firstZeroHit X) q (hq.trans (min_le_left _ _))
  · exact boundedStopClock_before (firstZeroHit Y) q (hq.trans (min_le_right _ _))

private theorem stopped_source_common_clock_difference_equation
    {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I Y S J : Ω → ContinuousPath)
    (hA : IsStoppedSourceSolution p v μ F W X R I)
    (hB : IsStoppedSourceSolution p v μ F W Y S J) :
    ∀ᵐ ω : Ω ∂μ,∀ T : ℝ≥0,
      let q := boundedClock (min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) T;
      X ω q-Y ω q=
        (∫ r in (0:ℝ)..(q:ℝ),
          CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))-
          CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)))+
        (I ω q-J ω q)+(R ω q-S ω q) := by
  filter_upwards [hA.equation,hB.equation,hA.physical,hB.physical]
    with ω hEqX hEqY hPhysX hPhysY
  intro T
  dsimp only
  let q := boundedClock (min (firstZeroHit (X ω)) (firstZeroHit (Y ω))) T
  have hcl := source_common_hit_clock_before_each (X ω) (Y ω) T
  have hx := hEqX q
  have hy := hEqY q
  rw [hcl.1] at hx
  rw [hcl.2] at hy
  have hprojX (r : ℝ) : extendedDrift p (X ω (Real.toNNReal r))=
      CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r)) := by
    rw [extendedDrift,generic_physical_projection_agrees _ (hPhysX _)]
  have hprojY (r : ℝ) : extendedDrift p (Y ω (Real.toNNReal r))=
      CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r)) := by
    rw [extendedDrift,generic_physical_projection_agrees _ (hPhysY _)]
  simp_rw [hprojX] at hx
  simp_rw [hprojY] at hy
  have hCX : Continuous (fun r : ℝ =>
      CurieWeiss.exactDrift p.N (beta p) (X ω (Real.toNNReal r))) :=
    (CurieWeiss.continuous_exactDrift p.N (beta p)).comp
      ((X ω).continuous.comp continuous_real_toNNReal)
  have hCY : Continuous (fun r : ℝ =>
      CurieWeiss.exactDrift p.N (beta p) (Y ω (Real.toNNReal r))) :=
    (CurieWeiss.continuous_exactDrift p.N (beta p)).comp
      ((Y ω).continuous.comp continuous_real_toNNReal)
  rw [intervalIntegral.integral_sub
    (hCX.intervalIntegrable (μ := volume) (0:ℝ) (q:ℝ))
    (hCY.intervalIntegrable (μ := volume) (0:ℝ) (q:ℝ))]
  change X ω q-Y ω q=_
  linarith [hx,hy]

/-! Exact finite algebra for later polynomial Ito-by-telescoping. This does
not assert convergence, integrability, a martingale identity or a QV limit. -/
private theorem source_difference_square_increment (d a m k : ℝ) :
    (d+(a+m+k))^2-d^2=
      2*d*a+2*d*m+2*d*k+m^2+(a+k)^2+2*m*(a+k) := by ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
