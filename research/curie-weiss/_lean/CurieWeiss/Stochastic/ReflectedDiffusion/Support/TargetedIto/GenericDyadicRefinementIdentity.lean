module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicFractionPrefixIdentity
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                            
                                                                        
private theorem generic_raw_terminal_cutoff_eq
    {Ω : Type*} (T : ℝ≥0) (n : ℕ) (τ : Ω → ℝ≥0∞)
    (H : ℝ≥0 → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) :
    genericRawStoppedDyadicSum T n (fun η => min (τ η) (T:ℝ≥0∞)) (fun q η => H q.val η) W ω=
      genericRawStoppedDyadicSum T n τ (fun q η => H q.val η) W ω := by
  by_cases hT : T=0
  · subst T
    simp only [genericRawStoppedDyadicSum,dyadicLeft,dyadicStepWidth,zero_div,mul_zero,
      zero_add,sub_self,mul_zero,Finset.sum_const_zero]
  have hu : 0<dyadicStepWidth T n := by
    unfold dyadicStepWidth
    exact div_pos (lt_of_le_of_ne (show (0:ℝ≥0)≤T from zero_le) (Ne.symm hT)) (by positivity)
  have htotal : ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n=T := by
    exact actual_dyadic_clock_total T n
  unfold genericRawStoppedDyadicSum
  apply Finset.sum_congr rfl
  intro k _
  have hleft : (dyadicLeft T n k).val<T :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hu).trans_eq htotal
  have hl : ((dyadicLeft T n k).val:ℝ≥0∞)<(T:ℝ≥0∞) := by exact_mod_cast hleft
  simp only [lt_min_iff,hl,and_true]

private theorem generic_raw_dyadic_integer_refinement_identity
    {Ω : Type*} (T : ℝ≥0) (a b : ℕ) (τ : Ω → ℝ≥0∞)
    (H : ℝ≥0 → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) :
    let u : ℝ≥0 := dyadicStepWidth T (a+b);
    genericRawStoppedDyadicSum T (a+b) τ (fun q η => H q.val η) W ω-
      genericRawStoppedDyadicSum T a τ (fun q η => H q.val η) W ω=
      ∑ i : Fin (2^a*2^b),
        (strictStoppedValue ((i.val:ℝ≥0)*u) (τ ω) (H ((i.val:ℝ≥0)*u) ω)-
         strictStoppedValue (((finProdFinEquiv.symm i).1.val:ℝ≥0)*(((2^b:ℕ):ℝ≥0)*u)) (τ ω)
          (H (((finProdFinEquiv.symm i).1.val:ℝ≥0)*(((2^b:ℕ):ℝ≥0)*u)) ω))*
        (W ω ((i.val:ℝ≥0)*u+u)-W ω ((i.val:ℝ≥0)*u)) := by
  dsimp only
  by_cases hT : T=0
  · subst T
    simp only [genericRawStoppedDyadicSum,dyadicLeft,dyadicStepWidth,zero_div,mul_zero,
      zero_add,sub_self,mul_zero,Finset.sum_const_zero,sub_zero]
  have hTp : 0<T := lt_of_le_of_ne (show (0:ℝ≥0)≤T from zero_le) (Ne.symm hT)
  have htotal : ((2^b:ℕ):ℝ≥0)*dyadicStepWidth T b=T := by
    exact actual_dyadic_clock_total T b
  have hf := generic_dyadic_fraction_prefix_identity T hTp (2^b) b a le_rfl τ H W ω
  have hc := generic_dyadic_fraction_coarse_identity T (2^b) b a τ H W ω
  rw [htotal,generic_raw_terminal_cutoff_eq] at hf
  rw [htotal] at hc
  rw [hf,hc]
  exact generic_integer_refinement_difference_identity W (2^a) (2^b) (dyadicStepWidth T (a+b)) τ H ω

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
