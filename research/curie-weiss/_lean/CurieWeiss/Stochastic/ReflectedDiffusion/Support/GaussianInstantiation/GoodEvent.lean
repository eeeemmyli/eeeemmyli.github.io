module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicSummability

/-!
Private literal measurable dyadic-good event. All defining operations are
countable; the event is not defined by an existential continuous path.
No sample subtype, new probability law or canonical path is defined here.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section

private def dyadicGood : Set (ℕ → ℝ) :=
  {x | (∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j) ∧
    (∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
      k < T * 2^n →
      ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n)}

private theorem dyadicGood_measurable : MeasurableSet dyadicGood := by
  have hdup : MeasurableSet {x : ℕ → ℝ |
      ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j} := by
    have he : {x : ℕ → ℝ | ∀ i j : ℕ, dyadicTime i = dyadicTime j → x i = x j} =
        ⋂ i : ℕ, ⋂ j : ℕ, {x : ℕ → ℝ | dyadicTime i = dyadicTime j → x i = x j} := by
      ext x
      simp
    rw [he]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : dyadicTime i = dyadicTime j
    · simpa only [hij, true_implies] using
        (measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℕ => ℝ) i)
          (measurable_pi_apply (X := fun _ : ℕ => ℝ) j))
    · simpa only [hij, false_implies, setOf_true] using
        (MeasurableSet.univ : MeasurableSet (univ : Set (ℕ → ℝ)))
  have hctrl : MeasurableSet {x : ℕ → ℝ | ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ k : ℕ, k < T * 2^n →
        ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n} := by
    have he : {x : ℕ → ℝ | ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ,
        N ≤ n → ∀ k : ℕ, k < T * 2^n →
          ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n} =
        ⋂ T : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ k : ℕ,
          {x : ℕ → ℝ | N ≤ n → k < T * 2^n →
            ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
      constructor
      · intro hx T
        obtain ⟨N, hN⟩ := hx T
        exact ⟨N, fun n k hn hk => hN n hn k hk⟩
      · intro hx T
        obtain ⟨N, hN⟩ := hx T
        exact ⟨N, fun n hn k hk => hN n k hn hk⟩
    rw [he]
    apply MeasurableSet.iInter
    intro T
    apply MeasurableSet.iUnion
    intro N
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iInter
    intro k
    have hineq : MeasurableSet {x : ℕ → ℝ |
        ‖x (Nat.pair n (k+1)) - x (Nat.pair n k)‖ ≤ dyadicRadius n} :=
      measurableSet_le
        (((measurable_pi_apply (X := fun _ : ℕ => ℝ) (Nat.pair n (k+1))).sub
          (measurable_pi_apply (X := fun _ : ℕ => ℝ) (Nat.pair n k))).norm)
        measurable_const
    by_cases hn : N ≤ n
    · by_cases hk : k < T * 2^n
      · simpa only [hn, hk, true_implies] using hineq
      · simpa only [hn, hk, true_implies, false_implies, setOf_true] using
          (MeasurableSet.univ : MeasurableSet (univ : Set (ℕ → ℝ)))
    · simpa only [hn, false_implies, setOf_true] using
        (MeasurableSet.univ : MeasurableSet (univ : Set (ℕ → ℝ)))
  exact hdup.inter hctrl

private theorem dyadicGood_ae :
    ∀ᵐ x ∂gaussianSequenceLaw dyadicTime, x ∈ dyadicGood := by
  filter_upwards [actual_dyadic_duplicate_consistency, actual_all_horizons_dyadic_control_ae]
    with x hdup hctrl
  exact ⟨hdup, fun T : ℕ => eventually_atTop.mp (hctrl T)⟩

private theorem dyadicGood_probability : gaussianSequenceLaw dyadicTime dyadicGood = 1 := by
  letI : IsProbabilityMeasure (gaussianSequenceLaw dyadicTime) :=
    gaussianSequenceLaw_probability dyadicTime
  exact (mem_ae_iff_prob_eq_one dyadicGood_measurable).mp dyadicGood_ae

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
