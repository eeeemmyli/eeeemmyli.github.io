module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalRegulator
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Actual continuous monotone regulator has zero dyadic quadratic variation,
pathwise. Its total increment is finite on every finite observed path; no
expectation or moment bound on the regulator is supplied. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualDyadicRegulatorSquareSum (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n), (canonicalCorrection h hp z hz f L hf hh W
    ((dyadicLeft T n i).val+dyadicStepWidth T n)-
    canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val)^2

private theorem actualDyadicRegulatorSquareSum_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧ ∀ n : ℕ,(dyadicStepWidth T n:ℝ)<δ →
      actualDyadicRegulatorSquareSum h hp z hz f L hf hh W T n≤
        ε*canonicalCorrection h hp z hz f L hf hh W T := by
  let K := canonicalCorrection h hp z hz f L hf hh W
  have hu := CompactSpace.uniformContinuous_of_continuous
    (K.continuous.comp (continuous_subtype_val : Continuous (fun r : Icc (0:ℝ≥0) T => r.val)))
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro n hn
  have hzero : K 0=0 := canonicalCorrection_initial h hp z hz f L hf hh W
  have htel : (∑ i : Fin (2^n), (K ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      K (dyadicLeft T n i).val))=K T := by
    rw [actual_dyadic_continuous_increment_sum,hzero,sub_zero]
  change (∑ i : Fin (2^n), (K ((dyadicLeft T n i).val+dyadicStepWidth T n)-
    K (dyadicLeft T n i).val)^2)≤ _
  calc
    _ ≤ ∑ i : Fin (2^n), ε*(K ((dyadicLeft T n i).val+dyadicStepWidth T n)-
        K (dyadicLeft T n i).val) := by
      apply Finset.sum_le_sum
      intro i _
      have hright := actual_dyadic_right_endpoint_le T n i
      have hd : dist (⟨(dyadicLeft T n i).val+dyadicStepWidth T n,zero_le,hright⟩ : Icc 0 T)
          (dyadicLeft T n i)<δ := by
        change |((dyadicLeft T n i).val+dyadicStepWidth T n:ℝ≥0)-( (dyadicLeft T n i).val:ℝ)|<δ
        rw [NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (dyadicStepWidth T n).coe_nonneg]
        exact hn
      have H := hmod hd
      change dist (K ((dyadicLeft T n i).val+dyadicStepWidth T n)) (K (dyadicLeft T n i).val)<ε at H
      have hpos : 0≤K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val :=
        sub_nonneg.mpr (canonicalCorrection_monotone h hp z hz f L hf hh W
          (le_add_of_nonneg_right zero_le))
      rw [Real.dist_eq,abs_of_nonneg hpos] at H
      simpa only [pow_two] using mul_le_mul_of_nonneg_right H.le hpos
    _ = ε*K T := by rw [←Finset.mul_sum,htel]

private theorem actualDyadicRegulatorSquareSum_tendsto_zero
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    Tendsto (actualDyadicRegulatorSquareSum h hp z hz f L hf hh W T) atTop (𝓝 0) := by
  let K := canonicalCorrection h hp z hz f L hf hh W
  have hK : 0≤K T := by
    have H := canonicalCorrection_monotone h hp z hz f L hf hh W (show (0:ℝ≥0)≤T from zero_le)
    rw [canonicalCorrection_initial] at H
    exact H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(K T+1)
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hbound⟩ := actualDyadicRegulatorSquareSum_bound h hp z hz f L hf hh W T η hη
  have hcost : η*K T<ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ)<K T+1)]
    nlinarith
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤actualDyadicRegulatorSquareSum h hp z hz f L hf hh W T n from
    Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact (hbound n hn).trans_lt hcost

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
