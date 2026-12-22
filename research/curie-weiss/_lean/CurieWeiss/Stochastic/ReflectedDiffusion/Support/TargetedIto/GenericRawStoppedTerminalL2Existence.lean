module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawDyadicPairCost
import Mathlib.MeasureTheory.Function.LpSpace.Complete
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                            
                                                                               
                                                                 
private theorem generic_raw_stopped_terminal_L2_existsUnique
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T : ℝ≥0) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : ℝ≥0 → Ω → ℝ) (hHN : ∀ q,Measurable[F q] (H q))
    (hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun q : Icc 0 T => H q.val ω))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤C) :
    let hHL2 : ∀ q : Icc 0 T,MemLp (H q.val) 2 μ := fun q => MemLp.of_bound
      ((hHN q.val).mono (F.le q.val) le_rfl).aestronglyMeasurable C
      (by filter_upwards [hB] with ω hω;simpa only [Real.norm_eq_abs] using hω q.val);
    let hSn : ∀ n,MemLp (genericRawStoppedDyadicSum T n τ (fun q η => H q.val η) W) 2 μ :=
      fun n => (generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ (fun q η => H q.val η)
        (fun q => hHN q.val) hHL2).1;
    ∃! Z : Lp ℝ 2 μ,Tendsto (fun n => (hSn n).toLp
      (genericRawStoppedDyadicSum T n τ (fun q η => H q.val η) W)) atTop (𝓝 Z) := by
  dsimp only
  have hHL2 (q : Icc 0 T) : MemLp (H q.val) 2 μ := by
    apply MemLp.of_bound ((hHN q.val).mono (F.le q.val) le_rfl).aestronglyMeasurable C
    filter_upwards [hB] with ω hω
    simpa only [Real.norm_eq_abs] using hω q.val
  let raw (n : ℕ) := genericRawStoppedDyadicSum T n τ (fun q η => H q.val η) W
  have hSn (n : ℕ) : MemLp (raw n) 2 μ :=
    (generic_raw_stopped_dyadic_moments μ F W hW T n τ hτ (fun q η => H q.val η)
      (fun q => hHN q.val) hHL2).1
  let Sn : ℕ → Lp ℝ 2 μ := fun n => (hSn n).toLp (raw n)
  have hsq (a b : ℕ) : ‖Sn (a+b)-Sn a‖^2=∫ ω : Ω,(raw (a+b) ω-raw a ω)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (Sn (a+b)) (Sn a),(hSn (a+b)).coeFn_toLp,(hSn a).coeFn_toLp]
      with ω hSub hFine hCoarse
    rw [hSub]
    simp only [Pi.sub_apply,Sn]
    rw [hFine,hCoarse,Real.inner_apply]
    ring
  have hCauchy : CauchySeq Sn := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hCost⟩ := generic_raw_dyadic_pair_cost μ F W hW T τ hτ H hHN hc C hC hB
      (ε^2) (sq_pos_of_pos hε)
    have hmesh : ∀ᶠ a : ℕ in atTop,(dyadicStepWidth T a:ℝ)<δ := by
      have hw := generic_dyadic_fraction_coarse_mesh_tendsto_zero T 1 0
      have hw' : Tendsto (fun a : ℕ => (dyadicStepWidth T a:ℝ)) atTop (𝓝 (0:ℝ)) := by
        simpa only [Nat.cast_one,NNReal.coe_one,one_mul,Nat.add_zero] using hw
      exact hw'.eventually (gt_mem_nhds hδ)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hmesh
    have hordered (a b : ℕ) (ha : N≤a) (hab : a≤b) : dist (Sn a) (Sn b)<ε := by
      have h := hCost a (b-a) (hN a ha)
      have he : a+(b-a)=b := Nat.add_sub_of_le hab
      have hs := hsq a (b-a)
      rw [he] at h hs
      rw [dist_comm,dist_eq_norm]
      nlinarith [norm_nonneg (Sn b-Sn a)]
    refine ⟨N,?_⟩
    intro a ha b hb
    rcases le_total a b with hab|hba
    · exact hordered a b ha hab
    · rw [dist_comm]
      exact hordered b a hb hba
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨Z,hZ,fun Y hY => tendsto_nhds_unique hY hZ⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
