module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericSourceIntegralConsequences
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

                                                                                 
                                                 
private theorem generic_mean_square_to_L2_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (hf : ∀ n,MemLp (f n) 2 μ)
    (hm : Tendsto (fun n => ∫ ω : Ω,(f n ω)^2 ∂μ) atTop (𝓝 (0:ℝ))) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
  let Z : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  have hsq (n : ℕ) : ‖Z n‖^2=∫ ω : Ω,(f n ω)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp] with ω hω
    change inner ℝ ((hf n).toLp (f n) ω) ((hf n).toLp (f n) ω)=(f n ω)^2
    rw [hω,Real.inner_apply]
    ring
  have hZ : Tendsto Z atTop (𝓝 (0:Lp ℝ 2 μ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hm.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
    rw [dist_zero_right]
    have hn' : ‖Z n‖^2<ε^2 := by simpa only [hsq] using hn
    nlinarith [norm_nonneg (Z n)]
  have hE := continuous_eNorm.continuousAt.tendsto.comp hZ
  simpa only [Z,Function.comp_def,Lp.eNorm_toLp,eNorm_zero] using hE

private theorem generic_mean_square_difference_transfers_L2_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hD : ∀ n,MemLp (fun ω => f n ω-g n ω) 2 μ)
    (hm : Tendsto (fun n => ∫ ω : Ω,(f n ω-g n ω)^2 ∂μ) atTop (𝓝 (0:ℝ)))
    (hg : Tendsto (fun n => eLpNorm (fun ω => g n ω-L ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞))) :
    Tendsto (fun n => eLpNorm (fun ω => f n ω-L ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
  have hd := generic_mean_square_to_L2_zero μ (fun n ω => f n ω-g n ω) hD hm
  have hsum : Tendsto (fun n => eLpNorm (fun ω => f n ω-g n ω) 2 μ+
      eLpNorm (fun ω => g n ω-L ω) 2 μ) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [add_zero] using hd.add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le) (fun n => ?_)
  have he : (fun ω => f n ω-L ω)=
      (fun ω => f n ω-g n ω)+(fun ω => g n ω-L ω) := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [he]
  exact eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤2)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
