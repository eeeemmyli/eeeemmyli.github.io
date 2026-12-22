module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedDyadicSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicFractionGeometry
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedPrefixWindow
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                              
                                                                           
                                                                              
private theorem generic_raw_random_clock_prefix_endpoint
    {Ω : Type*} (T : ℝ≥0) (n : ℕ) (τ θ : Ω → ℝ≥0∞)
    (H : Icc 0 T → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) :
    ∃ (m : ℕ),m≤2^n ∧
      genericRawStoppedDyadicSum T n (fun η => min (τ η) (θ η)) H W ω=
        genericRawStoppedDyadicSum T n
          (fun η => min (τ η) ((((m:ℝ≥0)*dyadicStepWidth T n) : ℝ≥0):ℝ≥0∞)) H W ω ∧
      boundedClock (min (τ ω) (θ ω)) T≤(m:ℝ≥0)*dyadicStepWidth T n ∧
      (m:ℝ≥0)*dyadicStepWidth T n≤boundedClock (min (τ ω) (θ ω)) T+dyadicStepWidth T n := by
  let u : ℝ≥0 := dyadicStepWidth T n
  let κ : ℝ≥0∞ := min (τ ω) (θ ω)
  obtain ⟨m,hm,hprefix,hsum⟩ := stopped_uniform_grid_prefix (0:C(ℝ≥0,ℝ)) u κ (2^n)
  have hwindow := stopped_uniform_grid_prefix_window u κ (2^n) m hm hprefix
  have htotal : ((2^n:ℕ):ℝ≥0)*u=T := by
    exact actual_dyadic_clock_total T n
  refine ⟨m,hm,?_,?_⟩
  · by_cases hu0 : u=0
    · simp only [genericRawStoppedDyadicSum,dyadicLeft,show dyadicStepWidth T n=0 from hu0,
        mul_zero,zero_add,sub_self,mul_zero,Finset.sum_const_zero]
    have hu : 0<u := lt_of_le_of_ne zero_le (Ne.symm hu0)
    unfold genericRawStoppedDyadicSum
    apply Finset.sum_congr rfl
    intro k _
    change (if (((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<κ then H (dyadicLeft T n k) ω else 0)*
        (W ω ((dyadicLeft T n k).val+u)-W ω (dyadicLeft T n k).val)=
      (if (((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<min (τ ω) (((m:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) then H (dyadicLeft T n k) ω else 0)*
        (W ω ((dyadicLeft T n k).val+u)-W ω (dyadicLeft T n k).val)
    by_cases hkm : k.val<m
    · have hl : (((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<κ := (hprefix k.val k.isLt).2 hkm
      have hτ : (((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<τ ω := hl.trans_le (min_le_left _ _)
      have hmclock : (((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<(((m:ℝ≥0)*u : ℝ≥0):ℝ≥0∞) := by
        exact_mod_cast mul_lt_mul_of_pos_right (show (k.val:ℝ≥0)<(m:ℝ≥0) by exact_mod_cast hkm) hu
      have hr := lt_min hτ hmclock
      rw [if_pos hl,if_pos hr]
    · have hl : ¬(((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<κ := fun h => hkm ((hprefix k.val k.isLt).1 h)
      have hml : (m:ℝ≥0)*u≤(k.val:ℝ≥0)*u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_gt hkm) zero_le
      have hr : ¬(((k.val:ℝ≥0)*u : ℝ≥0):ℝ≥0∞)<min (τ ω) ((((m:ℝ≥0)*u) : ℝ≥0):ℝ≥0∞) :=
        not_lt_of_ge ((min_le_right _ _).trans (by exact_mod_cast hml))
      rw [if_neg hl,if_neg hr]
  · simpa only [htotal,boundedStopClock,boundedClock] using hwindow

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
