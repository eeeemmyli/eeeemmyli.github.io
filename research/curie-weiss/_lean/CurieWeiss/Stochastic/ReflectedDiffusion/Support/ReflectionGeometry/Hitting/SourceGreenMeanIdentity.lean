module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceGreenExpectations
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceCoefficientProfiles
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual constructed-path first-hitting-time expectation identity. Every
use of the unbounded toReal clock occurs AFTER the proved finite first moment.
This is not yet identification with a uniquely characterized source SDE law. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GreenBackward GaussianInstantiation.Realization
noncomputable section

private theorem paper_finite_hit_eventually_below_nat (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (hfin : paperEqualityHit p i W≠∞) :
    ∀ᶠ n : ℕ in atTop,paperEqualityHit p i W≤(n:ℝ≥0∞) := by
  let r : ℝ≥0 := (paperEqualityHit p i W).toNNReal
  have he : (r:ℝ≥0∞)=paperEqualityHit p i W := ENNReal.coe_toNNReal hfin
  obtain ⟨N,hN⟩ := exists_nat_gt (r:ℝ)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [←he]
  have hrn : (r:ℝ)≤(n:ℝ) := hN.le.trans (by exact_mod_cast hn)
  exact_mod_cast hrn

private theorem paper_first_hit_mean_eq_GD (p : Parameters) (i : Initial p) :
    (∫ W : C(ℝ≥0,ℝ),(paperEqualityHit p i W).toReal ∂pathLaw)=GD p i := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  obtain ⟨hMoment,hfin,hτI,hτE⟩ := paper_first_hit_integrable p i
  obtain ⟨a,b,ha,hb,hpos⟩ := actual_amplitude_positive_padding p
  have hCont : ContinuousOn (actualGreenValue p) (Icc (-1:ℝ) 0) :=
    (actualGreenValue_continuousOn_closed p a b ha hb hpos).mono (by
      intro x hx
      exact ⟨ha.le.trans hx.1,hx.2.trans hb.le⟩)
  obtain ⟨C,hC,hBound⟩ := paper_physical_test_bounded p i (actualGreenValue p) hCont
  have hGlim : Tendsto
      (fun n : ℕ => ∫ W : C(ℝ≥0,ℝ),actualGreenValue p (paperStoppedPhysicalMap p i W (n:ℝ≥0)) ∂pathLaw)
      atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun _ : C(ℝ≥0,ℝ) => C)
      (fun n => (paper_Green_stopped_expectation p i (n:ℝ≥0)).1.aestronglyMeasurable)
      (integrable_const C)
      (fun n => Filter.Eventually.of_forall (fun W => by
        simpa only [Real.norm_eq_abs] using hBound W (n:ℝ≥0))) (by
        filter_upwards [hfin] with W hW
        apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr'
        filter_upwards [paper_finite_hit_eventually_below_nat p i W hW] with n hn
        rw [paperStoppedPhysicalMap_after p i W (n:ℝ≥0) hn,actualGreenValue_dirichlet])
    simpa only [integral_zero] using H
  have hClim : Tendsto
      (fun n : ℕ => ∫ W : C(ℝ≥0,ℝ),(boundedStopClock (paperEqualityHit p i W) (n:ℝ≥0):ℝ) ∂pathLaw)
      atTop (𝓝 (∫ W : C(ℝ≥0,ℝ),(paperEqualityHit p i W).toReal ∂pathLaw)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun W : C(ℝ≥0,ℝ) => (paperEqualityHit p i W).toReal)
      (fun n => (paper_bounded_clock_integrable p i (n:ℝ≥0)).aestronglyMeasurable) hτI
    · intro n
      filter_upwards [hfin] with W hW
      rw [Real.norm_eq_abs,abs_of_nonneg (boundedStopClock (paperEqualityHit p i W) (n:ℝ≥0)).coe_nonneg]
      have H : (boundedStopClock (paperEqualityHit p i W) (n:ℝ≥0):ℝ≥0∞)≤paperEqualityHit p i W := by
        rw [boundedStopClock_coe]
        exact min_le_right _ _
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hW H
    · filter_upwards [hfin] with W hW
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (paperEqualityHit p i W).toReal)
        atTop (𝓝 (paperEqualityHit p i W).toReal)).congr'
      filter_upwards [paper_finite_hit_eventually_below_nat p i W hW] with n hn
      have H : (boundedStopClock (paperEqualityHit p i W) (n:ℝ≥0):ℝ≥0∞)=paperEqualityHit p i W := by
        rw [boundedStopClock_coe,ENNReal.coe_natCast,min_eq_right hn]
      have he := congrArg ENNReal.toReal H
      simpa only [ENNReal.coe_toReal] using he.symm
  have hSum := hGlim.add hClim
  have he : (fun n : ℕ =>
      (∫ W : C(ℝ≥0,ℝ),actualGreenValue p (paperStoppedPhysicalMap p i W (n:ℝ≥0)) ∂pathLaw)+
      (∫ W : C(ℝ≥0,ℝ),(boundedStopClock (paperEqualityHit p i W) (n:ℝ≥0):ℝ) ∂pathLaw))=
      (fun _ : ℕ => GD p i) :=
    funext (fun n => (paper_Green_stopped_expectation p i (n:ℝ≥0)).2)
  rw [he,zero_add] at hSum
  exact tendsto_nhds_unique hSum tendsto_const_nhds

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
