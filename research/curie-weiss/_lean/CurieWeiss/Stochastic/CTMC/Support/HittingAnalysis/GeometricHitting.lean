module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.RecursionBridge
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Private actual-skeleton block contraction and almost-sure hitting.
All constants here may depend on the fixed physical parameters. These are
not estimates uniform in the near-critical parameter regime.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem survival_sum_alive (p : Parameters) (start : State p) (n : ℕ) :
    skeletonLaw p start {y | Preorder.frestrictLe n y ∈ avoidingPrefix p n} =
      ∑ i : State p, aliveMass p start n i :=
  finite_event_partition (skeletonLaw p start) _ (fun y => y n) (measurable_pi_apply n)

private theorem initial_backward_pairing (p : Parameters) (start : State p) (n : ℕ) :
    (∑ i : State p, aliveMass p start 0 i *
      backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) n i) =
      backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) n start := by
  classical
  simp_rw [aliveMass_initial]
  by_cases hs : start = targetState p
  · simp [hs, killed_backward_target_zero]
  · simp [hs]

private theorem actual_survival_split (p : Parameters) (start : State p) (n m : ℕ) :
    skeletonLaw p start {y | Preorder.frestrictLe (n+m) y ∈ avoidingPrefix p (n+m)} =
      ∑ i : State p, aliveMass p start n i *
        backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) m i := by
  calc
    _ = backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1)
        (n+m) start := actual_survival_backward_recursion p start (n+m)
    _ = ∑ i : State p, aliveMass p start 0 i *
        backwardFinite (killedWeight p) (fun i => if i = targetState p then 0 else 1) (n+m) i :=
      (initial_backward_pairing p start (n+m)).symm
    _ = _ := (finite_forward_backward_pairing (killedWeight p) _ (aliveMass p start)
      (aliveMass_killed_recurrence p start) n m).symm

private theorem actual_survival_block_contraction (p : Parameters)
    (α : ℝ) (hα : ∀ i : State p, α ≤ finiteHitRecursion p p.N i)
    (start : State p) (n : ℕ) :
    skeletonLaw p start {y | Preorder.frestrictLe (n+p.N) y ∈ avoidingPrefix p (n+p.N)} ≤
      skeletonLaw p start {y | Preorder.frestrictLe n y ∈ avoidingPrefix p n} *
        ENNReal.ofReal (1-α) := by
  rw [actual_survival_split]
  calc
    _ ≤ ∑ i : State p, aliveMass p start n i * ENNReal.ofReal (1-α) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_right
      rw [backward_survival_complement]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hα i) 1)
    _ = (∑ i : State p, aliveMass p start n i) * ENNReal.ofReal (1-α) :=
      (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [← survival_sum_alive]

private theorem actual_geometric_survival (p : Parameters) :
    ∃ c : ℝ≥0∞, c < 1 ∧ ∀ (start : State p) (l : ℕ),
      skeletonLaw p start {y |
        Preorder.frestrictLe (l*p.N) y ∈ avoidingPrefix p (l*p.N)} ≤ c ^ l := by
  obtain ⟨α, hαpos, hα1, hα⟩ := finiteHitRecursion_uniform_block p
  let c : ℝ≥0∞ := ENNReal.ofReal (1-α)
  have hc : c < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  refine ⟨c, hc, ?_⟩
  intro start l
  induction l with
  | zero =>
      simpa only [pow_zero] using
        (prob_le_one (μ := skeletonLaw p start)
          (s := {y | Preorder.frestrictLe (0*p.N) y ∈ avoidingPrefix p (0*p.N)}))
  | succ l ih =>
      calc
        _ = skeletonLaw p start {y |
            Preorder.frestrictLe (l*p.N+p.N) y ∈ avoidingPrefix p (l*p.N+p.N)} := by
          rw [Nat.succ_mul]
        _ ≤ skeletonLaw p start {y |
            Preorder.frestrictLe (l*p.N) y ∈ avoidingPrefix p (l*p.N)} * c :=
          actual_survival_block_contraction p α hα start (l*p.N)
        _ ≤ c ^ l * c := mul_le_mul_left ih c
        _ = c ^ (l+1) := (pow_succ c l).symm

private theorem skeleton_hits_target_ae (p : Parameters) (start : State p) :
    ∀ᵐ y ∂skeletonLaw p start, ∃ n : ℕ, y n = targetState p := by
  classical
  obtain ⟨c, hc, hgeom⟩ := actual_geometric_survival p
  have hbound : ∀ l : ℕ,
      skeletonLaw p start {y | ¬ ∃ n : ℕ, y n = targetState p} ≤ c ^ l := by
    intro l
    apply (measure_mono ?_).trans (hgeom start l)
    intro y hy
    apply (avoidingPrefix_iff p (l*p.N) y).mpr
    intro n hn hhit
    exact hy ⟨n, hhit⟩
  have hzero : skeletonLaw p start {y | ¬ ∃ n : ℕ, y n = targetState p} = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
        (Eventually.of_forall hbound)
    · exact bot_le
  exact ae_iff.mpr hzero

end
end CurieWeiss.Stochastic.CTMC
