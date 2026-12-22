module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Genuine compact-time mean-square modulus over an arbitrary probability
space. DCT uses only original coefficient continuity and one common AE bound;
no stopped-indicator continuity or sample-uniform modulus is assumed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

private theorem generic_bounded_integrand_joint_mean_square_continuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ≥0) (H : Icc 0 T → Ω → ℝ) (hH : ∀ r,Measurable (H r))
    (hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun r : Icc 0 T => H r ω))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ r : Icc 0 T,|H r ω|≤C) :
    Continuous (fun q : Icc 0 T×Icc 0 T => ∫ ω : Ω,(H q.1 ω-H q.2 ω)^2 ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto _ (𝓝 q) _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => 4*C^2)
  · exact Filter.Eventually.of_forall (fun r => (((hH r.1).sub (hH r.2)).pow_const 2).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro r
    filter_upwards [hB] with ω hω
    have ha : |H r.1 ω-H r.2 ω|≤2*C := (abs_sub _ _).trans (by linarith [hω r.1,hω r.2])
    have hs := mul_self_le_mul_self (abs_nonneg (H r.1 ω-H r.2 ω)) ha
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (H r.1 ω-H r.2 ω)]
  · exact integrable_const (4*C^2)
  · filter_upwards [hc] with ω hω
    exact (((hω.comp continuous_fst).sub (hω.comp continuous_snd)).pow 2).continuousAt.tendsto

private theorem generic_bounded_integrand_uniform_mean_square
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ≥0) (H : Icc 0 T → Ω → ℝ) (hH : ∀ r,Measurable (H r))
    (hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun r : Icc 0 T => H r ω))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ r : Icc 0 T,|H r ω|≤C) :
    ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧ ∀ r s : Icc 0 T,dist r s<δ →
      (∫ ω : Ω,(H r ω-H s ω)^2 ∂μ)<ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (generic_bounded_integrand_joint_mean_square_continuous μ T H hH hc C hC hB)
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro r s hrs
  have hd : dist ((r,s):Icc 0 T×Icc 0 T) (r,r)<δ := by
    simpa only [dist_prod_same_left,dist_comm] using hrs
  have Hcost := hmod hd
  change dist (∫ ω : Ω,(H r ω-H s ω)^2 ∂μ) (∫ ω : Ω,(H r ω-H r ω)^2 ∂μ)<ε at Hcost
  have hzero : (∫ ω : Ω,(H r ω-H r ω)^2 ∂μ)=0 := by simp
  rw [hzero,Real.dist_eq,sub_zero] at Hcost
  exact (le_abs_self _).trans_lt Hcost

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
