module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicFractionPrefixIdentity
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericIntegerUniformModulus
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

/-! Actual common-horizon cutoff and short-horizon dyadic sums agree in L2
at EVERY dyadic fraction k*T/2^r. This is finite-sum convergence, not yet a
martingale theorem. T=0 is excluded here only for exact grid-prefix algebra. -/
private theorem generic_dyadic_fraction_raw_difference_moment_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T : ℝ≥0) (hT : 0<T) (k r : ℕ) (hk : k≤2^r)
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : ℝ≥0 → Ω → ℝ) (hHN : ∀ q,Measurable[F q] (H q))
    (hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun q : Icc 0 T => H q.val ω))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤C) :
    let S : ℝ≥0 := (k:ℝ≥0)*dyadicStepWidth T r;
    let D : ℕ → Ω → ℝ := fun n ω =>
      genericRawStoppedDyadicSum T (n+r) (fun η => min (τ η) (S:ℝ≥0∞)) (fun q η => H q.val η) W ω-
      genericRawStoppedDyadicSum S n τ (fun q η => H q.val η) W ω;
    (∀ n : ℕ,MemLp (D n) 2 μ) ∧
      Tendsto (fun n : ℕ => ∫ ω : Ω,(D n ω)^2 ∂μ) atTop (𝓝 (0:ℝ)) := by
  dsimp only
  let S : ℝ≥0 := (k:ℝ≥0)*dyadicStepWidth T r
  let u (n : ℕ) : ℝ≥0 := dyadicStepWidth T (n+r)
  let D (n : ℕ) (ω : Ω) : ℝ :=
    genericRawStoppedDyadicSum T (n+r) (fun η => min (τ η) (S:ℝ≥0∞)) (fun q η => H q.val η) W ω-
    genericRawStoppedDyadicSum S n τ (fun q η => H q.val η) W ω
  have hEq (n : ℕ) : D n=(fun ω : Ω => ∑ a : Fin (2^n*k),
      (strictStoppedValue ((a.val:ℝ≥0)*u n) (τ ω) (H ((a.val:ℝ≥0)*u n) ω)-
       strictStoppedValue (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((k:ℝ≥0)*u n)) (τ ω)
        (H (((finProdFinEquiv.symm a).1.val:ℝ≥0)*((k:ℝ≥0)*u n)) ω))*
      (W ω ((a.val:ℝ≥0)*u n+u n)-W ω ((a.val:ℝ≥0)*u n))) := by
    funext ω
    dsimp only [D,S]
    rw [generic_dyadic_fraction_prefix_identity T hT k r n hk τ H W ω,
      generic_dyadic_fraction_coarse_identity T k r n τ H W ω]
    exact generic_integer_refinement_difference_identity W (2^n) k (u n) τ H ω
  have hCost (n : ℕ) := generic_integer_refinement_square_cost μ F W hW (2^n) k (u n) τ hτ H hHN C hC hB
  refine ⟨fun n => ?_,?_⟩
  · change MemLp (D n) 2 μ
    rw [hEq n]
    exact (hCost n).1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η : ℝ := ε/(8*((T:ℝ)+1))
    let ζ : ℝ := ε/(8*(C^2+1))
    have hη : 0<η := by dsimp [η];positivity
    have hζ : 0<ζ := by dsimp [ζ];positivity
    have hH : ∀ q : ℝ≥0,Measurable (H q) := fun q => (hHN q).mono (F.le q) le_rfl
    obtain ⟨δ,hδ,hMod⟩ := generic_integer_expected_coefficient_cost_uniform μ T H hH hc C hC hB η hη
    have hsmall : ∀ᶠ n : ℕ in atTop,((k:ℝ≥0)*u n:ℝ)<min δ ζ :=
      (generic_dyadic_fraction_coarse_mesh_tendsto_zero T k r).eventually (gt_mem_nhds (lt_min hδ hζ))
    have hηCost : 2*(T:ℝ)*η<ε/2 := by
      have he : 2*(T:ℝ)*η=(2*(T:ℝ)*ε)/(8*((T:ℝ)+1)) := by dsimp [η];ring
      rw [he,div_lt_iff₀ (by positivity : (0:ℝ)<8*((T:ℝ)+1))]
      nlinarith [T.coe_nonneg,hε,mul_nonneg T.coe_nonneg hε.le]
    have hζCost : 2*C^2*ζ<ε/2 := by
      have he : 2*C^2*ζ=(2*C^2*ε)/(8*(C^2+1)) := by dsimp [ζ];ring
      rw [he,div_lt_iff₀ (by positivity : (0:ℝ)<8*(C^2+1))]
      nlinarith [sq_nonneg C,hε,mul_nonneg (sq_nonneg C) hε.le]
    filter_upwards [hsmall] with n hn
    have htotal : ((2^n*k:ℕ):ℝ≥0)*u n≤T := by
      change ((2^n*k:ℕ):ℝ≥0)*dyadicStepWidth T (n+r)≤T
      rw [generic_dyadic_fraction_total T k r n]
      exact generic_dyadic_fraction_le T k r hk
    have hCoef := hMod (2^n) k (u n) htotal (hn.trans_le (min_le_left _ _))
    have hMom : (∫ ω : Ω,(D n ω)^2 ∂μ)≤
        2*(T:ℝ)*η+2*C^2*((k:ℝ≥0)*u n:ℝ) := by
      rw [hEq n]
      exact (hCost n).2.trans (by linarith [hCoef])
    have hTail : 2*C^2*((k:ℝ≥0)*u n:ℝ)≤2*C^2*ζ :=
      mul_le_mul_of_nonneg_left (hn.trans_le (min_le_right _ _)).le (by positivity)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun ω => sq_nonneg (D n ω)))]
    linarith [hMom,hTail,hηCost,hζCost]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
