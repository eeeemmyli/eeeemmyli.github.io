module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericDyadicRefinementIdentity
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericIntegerUniformModulus
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                          
                                                                         
private theorem generic_raw_dyadic_pair_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (T : ℝ≥0) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ)
    (H : ℝ≥0 → Ω → ℝ) (hHN : ∀ q,Measurable[F q] (H q))
    (hc : ∀ᵐ ω : Ω ∂μ,Continuous (fun q : Icc 0 T => H q.val ω))
    (C : ℝ) (hC : 0≤C) (hB : ∀ᵐ ω : Ω ∂μ,∀ q : ℝ≥0,|H q ω|≤C) :
    ∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧ ∀ a b : ℕ,(dyadicStepWidth T a:ℝ)<δ →
      (∫ ω : Ω,(genericRawStoppedDyadicSum T (a+b) τ (fun q η => H q.val η) W ω-
        genericRawStoppedDyadicSum T a τ (fun q η => H q.val η) W ω)^2 ∂μ)<ε := by
  intro ε hε
  let η : ℝ := ε/(8*((T:ℝ)+1))
  let ζ : ℝ := ε/(8*(C^2+1))
  have hη : 0<η := by dsimp [η];positivity
  have hζ : 0<ζ := by dsimp [ζ];positivity
  have hHM (q : ℝ≥0) : Measurable (H q) := (hHN q).mono (F.le q) le_rfl
  obtain ⟨δ,hδ,hMod⟩ := generic_integer_expected_coefficient_cost_uniform μ T H hHM hc C hC hB η hη
  refine ⟨min δ ζ,lt_min hδ hζ,?_⟩
  intro a b hsmall
  let u : ℝ≥0 := dyadicStepWidth T (a+b)
  have htotalB : ((2^b:ℕ):ℝ≥0)*dyadicStepWidth T b=T := by
    exact actual_dyadic_clock_total T b
  have hmesh : ((2^b:ℕ):ℝ≥0)*u=dyadicStepWidth T a := by
    have h := generic_dyadic_fraction_width T (2^b) b a
    rw [htotalB] at h
    exact h.symm
  have htotal : ((2^a*2^b:ℕ):ℝ≥0)*u≤T := by
    have h := generic_dyadic_fraction_total T (2^b) b a
    rw [htotalB] at h
    exact h.le
  have hmeshR := congrArg (fun z : ℝ≥0 => (z:ℝ)) hmesh
  simp only [NNReal.coe_mul] at hmeshR
  have hcoef := hMod (2^a) (2^b) u htotal (by rw [hmeshR];exact hsmall.trans_le (min_le_left _ _))
  have hCost := generic_integer_refinement_square_cost μ F W hW (2^a) (2^b) u τ hτ H hHN C hC hB
  have hEq : (fun ω : Ω => genericRawStoppedDyadicSum T (a+b) τ (fun q η => H q.val η) W ω-
        genericRawStoppedDyadicSum T a τ (fun q η => H q.val η) W ω)=
      (fun ω => ∑ i : Fin (2^a*2^b),
        (strictStoppedValue ((i.val:ℝ≥0)*u) (τ ω) (H ((i.val:ℝ≥0)*u) ω)-
         strictStoppedValue (((finProdFinEquiv.symm i).1.val:ℝ≥0)*(((2^b:ℕ):ℝ≥0)*u)) (τ ω)
          (H (((finProdFinEquiv.symm i).1.val:ℝ≥0)*(((2^b:ℕ):ℝ≥0)*u)) ω))*
        (W ω ((i.val:ℝ≥0)*u+u)-W ω ((i.val:ℝ≥0)*u))) :=
    funext (generic_raw_dyadic_integer_refinement_identity T a b τ H W)
  have hEqPoint (ω : Ω) := congrFun hEq ω
  have hBound : (∫ ω : Ω,(genericRawStoppedDyadicSum T (a+b) τ (fun q η => H q.val η) W ω-
        genericRawStoppedDyadicSum T a τ (fun q η => H q.val η) W ω)^2 ∂μ)≤
      2*(T:ℝ)*η+2*C^2*(dyadicStepWidth T a:ℝ) := by
    simp_rw [hEqPoint]
    exact hCost.2.trans (by rw [hmeshR];linarith [hcoef])
  have hA : 2*(T:ℝ)*η<ε/2 := by
    have he : 2*(T:ℝ)*η=(2*(T:ℝ)*ε)/(8*((T:ℝ)+1)) := by dsimp [η];ring
    rw [he,div_lt_iff₀ (by positivity : (0:ℝ)<8*((T:ℝ)+1))]
    nlinarith [T.coe_nonneg,hε,mul_nonneg T.coe_nonneg hε.le]
  have hBcost : 2*C^2*ζ<ε/2 := by
    have he : 2*C^2*ζ=(2*C^2*ε)/(8*(C^2+1)) := by dsimp [ζ];ring
    rw [he,div_lt_iff₀ (by positivity : (0:ℝ)<8*(C^2+1))]
    nlinarith [sq_nonneg C,hε,mul_nonneg (sq_nonneg C) hε.le]
  have hmeshcost : 2*C^2*(dyadicStepWidth T a:ℝ)≤2*C^2*ζ :=
    mul_le_mul_of_nonneg_left (hsmall.trans_le (min_le_right _ _)).le (by positivity)
  linarith

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
