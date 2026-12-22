module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericMeanSquareToL2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

                                                                                 
private theorem generic_L2_limit_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (L : Ω → ℝ) (hf : ∀ n,MemLp (f n) 2 μ) (hL : MemLp L 2 μ)
    (hc : Tendsto (fun n => eLpNorm (fun ω => f n ω-L ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞))) :
    Tendsto (fun n => ∫ ω : Ω,(f n ω)^2 ∂μ) atTop (𝓝 (∫ ω : Ω,(L ω)^2 ∂μ)) := by
  let Z : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let Y : Lp ℝ 2 μ := hL.toLp L
  have he (n : ℕ) : eLpNorm (fun ω : Ω => Z n ω-L ω) 2 μ=
      eLpNorm (fun ω : Ω => f n ω-L ω) 2 μ :=
    eLpNorm_congr_ae ((hf n).coeFn_toLp.sub Filter.EventuallyEq.rfl)
  have hz : Tendsto Z atTop (𝓝 Y) := by
    apply Lp.tendsto_Lp_of_tendsto_eLpNorm L hL
    change Tendsto (fun n => eLpNorm (fun ω : Ω => Z n ω-L ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞))
    simpa only [he] using hc
  have hsq (A : Ω → ℝ) (hA : MemLp A 2 μ) :
      ‖hA.toLp A‖^2=∫ ω : Ω,(A ω)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp] with ω hω
    rw [hω,Real.inner_apply]
    ring
  simpa only [Z,Y,hsq] using hz.norm.pow 2

private theorem generic_L2_difference_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : ℕ → Ω → ℝ) (L M : Ω → ℝ)
    (hf : Tendsto (fun n => eLpNorm (fun ω => f n ω-L ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞)))
    (hg : Tendsto (fun n => eLpNorm (fun ω => g n ω-M ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞))) :
    Tendsto (fun n => eLpNorm (fun ω => (f n ω-g n ω)-(L ω-M ω)) 2 μ)
      atTop (𝓝 (0:ℝ≥0∞)) := by
  have hsum : Tendsto (fun n => eLpNorm (fun ω => f n ω-L ω) 2 μ+
      eLpNorm (fun ω => g n ω-M ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [add_zero] using hf.add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => bot_le) (fun n => ?_)
  have he : (fun ω => (f n ω-g n ω)-(L ω-M ω))=
      (fun ω => f n ω-L ω)+(-(fun ω => g n ω-M ω)) := by
    funext ω
    simp only [Pi.add_apply,Pi.neg_apply]
    ring
  rw [he]
  exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤2)).trans_eq (by rw [eLpNorm_neg])

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
