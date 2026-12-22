module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedTimeRiemann
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

                                                                        
                                                                 
private def sourceDyadicAbsIncrementSum (P : ContinuousPath) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n),|P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val|
private def sourceDyadicSquareIncrementSum (P : ContinuousPath) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n),(P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val)^2

private theorem continuous_dyadic_square_bound_of_variation
    (P : ContinuousPath) (T : ℝ≥0) (V : ℝ) (hV : 0≤V) (n : ℕ)
    (hv : sourceDyadicAbsIncrementSum P T n≤V) :
    sourceDyadicSquareIncrementSum P T n≤V^2 := by
  have hsingle (k : Fin (2^n)) :
      |P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val|≤V :=
    (Finset.single_le_sum (fun j _ => abs_nonneg
      (P ((dyadicLeft T n j).val+dyadicStepWidth T n)-P (dyadicLeft T n j).val))
      (Finset.mem_univ k)).trans hv
  calc
    _ ≤ ∑ k : Fin (2^n),V*|P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val| := by
      apply Finset.sum_le_sum
      intro k _
      have h := mul_le_mul_of_nonneg_right (hsingle k) (abs_nonneg
        (P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val))
      simpa only [←pow_two,sq_abs] using h
    _ = V*sourceDyadicAbsIncrementSum P T n := by rw [←Finset.mul_sum];rfl
    _ ≤ V^2 := by nlinarith [mul_le_mul_of_nonneg_left hv hV]

private theorem continuous_dyadic_square_tendsto_zero_of_variation
    (P : ContinuousPath) (T : ℝ≥0) (V : ℝ) (hV : 0≤V)
    (hv : ∀ n : ℕ,sourceDyadicAbsIncrementSum P T n≤V) :
    Tendsto (sourceDyadicSquareIncrementSum P T) atTop (𝓝 0) := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (P.continuous.comp (continuous_subtype_val : Continuous (fun q : Icc (0:ℝ≥0) T => q.val)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(V+1)
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu η hη
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤sourceDyadicSquareIncrementSum P T n from
    Finset.sum_nonneg (fun k _ => sq_nonneg _))]
  have hcost : sourceDyadicSquareIncrementSum P T n≤η*V := by
    calc
      _ ≤ ∑ k : Fin (2^n),η*|P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val| := by
        apply Finset.sum_le_sum
        intro k _
        have hright := actual_dyadic_right_endpoint_le T n k
        have hd : dist (⟨(dyadicLeft T n k).val+dyadicStepWidth T n,zero_le,hright⟩ : Icc 0 T)
            (dyadicLeft T n k)<δ := by
          change |((dyadicLeft T n k).val+dyadicStepWidth T n:ℝ≥0)-( (dyadicLeft T n k).val:ℝ)|<δ
          rw [NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (dyadicStepWidth T n).coe_nonneg]
          exact hn
        have h := hmod hd
        change |P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val|<η at h
        have hmul := mul_le_mul_of_nonneg_right h.le (abs_nonneg
          (P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val))
        simpa only [←pow_two,sq_abs] using hmul
      _ = η*sourceDyadicAbsIncrementSum P T n := by rw [←Finset.mul_sum];rfl
      _ ≤ η*V := mul_le_mul_of_nonneg_left (hv n) hη.le
  apply hcost.trans_lt
  dsimp [η]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0<V+1)]
  nlinarith

private theorem actual_time_primitive_increment_abs_bound
    (H : ContinuousPath) (B : ℝ) (hB : ∀ q : ℝ≥0,|H q|≤B)
    (s t : ℝ≥0) (hst : s≤t) :
    |actualTimePrimitive H t-actualTimePrimitive H s|≤B*((t:ℝ)-(s:ℝ)) := by
  rw [actualTimePrimitive_increment]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (s:ℝ)) (b := (t:ℝ)) (f := fun r : ℝ => H (Real.toNNReal r))
    (C := B) (fun r _ => by simpa only [Real.norm_eq_abs] using hB (Real.toNNReal r))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤(t:ℝ) by exact_mod_cast hst))]
    using h

private theorem stopped_primitive_pair_regulator_variation_bound
    (H P R S : ContinuousPath) (θ : ℝ≥0∞) (B : ℝ) (hB : 0≤B)
    (hHB : ∀ q : ℝ≥0,|H q|≤B) (hR0 : R 0=0) (hS0 : S 0=0)
    (hR : Monotone R) (hS : Monotone S)
    (hP : ∀ t : ℝ≥0,P t=actualTimePrimitive H (boundedClock θ t)+R t-S t)
    (T : ℝ≥0) (n : ℕ) :
    sourceDyadicAbsIncrementSum P T n≤B*(T:ℝ)+R T+S T := by
  let Q : ContinuousPath := ⟨fun t => (boundedClock θ t:ℝ),
    NNReal.continuous_coe.comp (boundedStopClock_continuous θ)⟩
  have hcell (k : Fin (2^n)) :
      |P ((dyadicLeft T n k).val+dyadicStepWidth T n)-P (dyadicLeft T n k).val|≤
      B*(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val)+
        (R ((dyadicLeft T n k).val+dyadicStepWidth T n)-R (dyadicLeft T n k).val)+
        (S ((dyadicLeft T n k).val+dyadicStepWidth T n)-S (dyadicLeft T n k).val) := by
    let s := (dyadicLeft T n k).val
    let t := s+dyadicStepWidth T n
    have hst : s≤t := le_add_of_nonneg_right zero_le
    have hA := actual_time_primitive_increment_abs_bound H B hHB
      (boundedClock θ s) (boundedClock θ t) (boundedStopClock_monotone θ hst)
    have hRpos := sub_nonneg.mpr (hR hst)
    have hSpos := sub_nonneg.mpr (hS hst)
    have he : P t-P s=(actualTimePrimitive H (boundedClock θ t)-actualTimePrimitive H (boundedClock θ s))+
        (R t-R s)-(S t-S s) := by rw [hP t,hP s];ring
    change |P t-P s|≤_
    rw [he]
    calc
      _ ≤ |(actualTimePrimitive H (boundedClock θ t)-actualTimePrimitive H (boundedClock θ s))+(R t-R s)|+|S t-S s| := abs_sub _ _
      _ ≤ |actualTimePrimitive H (boundedClock θ t)-actualTimePrimitive H (boundedClock θ s)|+|R t-R s|+|S t-S s| :=
        by
          have htriangle := abs_add_le
            (actualTimePrimitive H (boundedClock θ t)-actualTimePrimitive H (boundedClock θ s))
            (R t-R s)
          linarith
      _ ≤ B*(Q t-Q s)+(R t-R s)+(S t-S s) := by
        rw [abs_of_nonneg hRpos,abs_of_nonneg hSpos]
        have hA' : |actualTimePrimitive H (boundedClock θ t)-actualTimePrimitive H (boundedClock θ s)|≤B*(Q t-Q s) := hA
        linarith
  have htelQ : (∑ k : Fin (2^n),(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val))=
      (boundedClock θ T:ℝ) := by
    rw [actual_dyadic_continuous_increment_sum]
    change (boundedClock θ T:ℝ)-(boundedClock θ 0:ℝ)=(boundedClock θ T:ℝ)
    rw [show boundedClock θ 0=0 from boundedStopClock_zero θ]
    simp only [NNReal.coe_zero,sub_zero]
  have htelR : (∑ k : Fin (2^n),(R ((dyadicLeft T n k).val+dyadicStepWidth T n)-R (dyadicLeft T n k).val))=R T := by
    rw [actual_dyadic_continuous_increment_sum,hR0,sub_zero]
  have htelS : (∑ k : Fin (2^n),(S ((dyadicLeft T n k).val+dyadicStepWidth T n)-S (dyadicLeft T n k).val))=S T := by
    rw [actual_dyadic_continuous_increment_sum,hS0,sub_zero]
  calc
    _ ≤ ∑ k : Fin (2^n),(B*(Q ((dyadicLeft T n k).val+dyadicStepWidth T n)-Q (dyadicLeft T n k).val)+
        (R ((dyadicLeft T n k).val+dyadicStepWidth T n)-R (dyadicLeft T n k).val)+
        (S ((dyadicLeft T n k).val+dyadicStepWidth T n)-S (dyadicLeft T n k).val)) :=
      Finset.sum_le_sum (fun k _ => hcell k)
    _ = B*(boundedClock θ T:ℝ)+R T+S T := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,htelQ,htelR,htelS]
    _ ≤ B*(T:ℝ)+R T+S T := by
      have hq : (boundedClock θ T:ℝ)≤(T:ℝ) := by exact_mod_cast boundedStopClock_le θ T
      linarith [mul_le_mul_of_nonneg_left hq hB]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
