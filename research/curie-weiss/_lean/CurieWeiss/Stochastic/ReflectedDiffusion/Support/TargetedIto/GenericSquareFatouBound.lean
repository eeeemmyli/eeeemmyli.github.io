module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericL2MomentLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
noncomputable section

                                                                              
                                                                               
private theorem generic_square_fatou_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (L : Ω → ℝ) (hf : ∀ n,MemLp (f n) 2 μ) (hL : MemLp L 2 μ)
    (hc : ∀ᵐ ω : Ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (L ω)))
    (b : ℕ → ℝ) (B : ℝ) (hb : Tendsto b atTop (𝓝 B))
    (hbound : ∀ n,(∫ ω : Ω,(f n ω)^2 ∂μ)≤b n) :
    (∫ ω : Ω,(L ω)^2 ∂μ)≤B := by
  have htruncate (K : ℝ) (hK : 0≤K) : (∫ ω : Ω,min ((L ω)^2) K ∂μ)≤B := by
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω : Ω => min ((f n ω)^2) K) μ :=
      (((hf n).aestronglyMeasurable.aemeasurable.pow_const 2).min aemeasurable_const).aestronglyMeasurable
    have hdom (n : ℕ) : ∀ᵐ ω : Ω ∂μ,‖min ((f n ω)^2) K‖≤K :=
      Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) hK)]
        exact min_le_right _ _)
    have hlim : Tendsto (fun n : ℕ => ∫ ω : Ω,min ((f n ω)^2) K ∂μ)
        atTop (𝓝 (∫ ω : Ω,min ((L ω)^2) K ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => K)
      · exact Filter.Eventually.of_forall hmeas
      · exact Filter.Eventually.of_forall hdom
      · exact integrable_const K
      · filter_upwards [hc] with ω hω
        exact (hω.pow 2).min tendsto_const_nhds
    have hle (n : ℕ) : (∫ ω : Ω,min ((f n ω)^2) K ∂μ)≤b n := by
      have hI : Integrable (fun ω : Ω => min ((f n ω)^2) K) μ :=
        Integrable.mono' (integrable_const K) (hmeas n) (hdom n)
      exact (integral_mono_ae hI (hf n).integrable_sq
        (Filter.Eventually.of_forall (fun ω => min_le_left ((f n ω)^2) K))).trans (hbound n)
    exact le_of_tendsto_of_tendsto hlim hb (Filter.Eventually.of_forall hle)
  have hlim : Tendsto (fun n : ℕ => ∫ ω : Ω,min ((L ω)^2) (n:ℝ) ∂μ)
      atTop (𝓝 (∫ ω : Ω,(L ω)^2 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω : Ω => (L ω)^2)
    · exact Filter.Eventually.of_forall (fun n =>
        ((hL.aestronglyMeasurable.aemeasurable.pow_const 2).min aemeasurable_const).aestronglyMeasurable)
    · apply Filter.Eventually.of_forall
      intro n
      exact Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_left _ _)
    · exact hL.integrable_sq
    · apply Filter.Eventually.of_forall
      intro ω
      have he : ∀ᶠ n : ℕ in atTop,(L ω)^2≤(n:ℝ) :=
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
          (eventually_ge_atTop ((L ω)^2))
      exact tendsto_const_nhds.congr' (he.mono (fun n hn => (min_eq_left hn).symm))
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (Filter.Eventually.of_forall (fun n => htruncate (n:ℝ) (Nat.cast_nonneg n)))

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
