module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.OccupationMean
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeMeasurable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
Private actual first-hit integrability from the genuine skeleton geometric
bound and independent exponential occupation costs. Constants depend on
fixed physical parameters; no new asymptotic hypothesis is imposed.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem geometric_floor_sum (N : ℕ) (hN : 0 < N) (c : ℝ≥0∞) :
    (∑' j : ℕ, c ^ (j / N)) = (N : ℝ≥0∞) * (1-c)⁻¹ := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  calc
    _ = ∑' j : ℕ, c ^ ((Nat.divModEquiv N j).1) :=
      tsum_congr fun j => rfl
    _ = ∑' q : ℕ × Fin N, c ^ q.1 :=
      (Nat.divModEquiv N).tsum_eq (fun q : ℕ × Fin N => c ^ q.1)
    _ = ∑' l : ℕ, ∑' r : Fin N, c ^ l :=
      tsum_prod (f := fun l : ℕ => fun r : Fin N => c ^ l)
    _ = ∑' l : ℕ, (N : ℝ≥0∞) * c ^ l := by
      apply tsum_congr
      intro l
      simp [tsum_fintype, nsmul_eq_mul]
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private theorem actual_survival_floor_bound (p : Parameters) (c : ℝ≥0∞)
    (hgeom : ∀ (start : State p) (l : ℕ),
      skeletonLaw p start {y |
        Preorder.frestrictLe (l*p.N) y ∈ avoidingPrefix p (l*p.N)} ≤ c ^ l)
    (start : State p) (j : ℕ) :
    skeletonLaw p start {y | Preorder.frestrictLe j y ∈ avoidingPrefix p j} ≤
      c ^ (j / p.N) := by
  apply (measure_mono ?_).trans (hgeom start (j / p.N))
  intro y hy
  apply (avoidingPrefix_iff p ((j / p.N)*p.N) y).mpr
  intro k hk
  exact (avoidingPrefix_iff p j y).mp hy k
    (hk.trans (Nat.div_mul_le_self j p.N))

private theorem firstHittingTime_has_finite_mean (p : Parameters) (start : State p) :
    (∫⁻ ω : Sample p, firstHittingTime p ω ∂sampleLaw p start) < ∞ := by
  obtain ⟨c, hc, hgeom⟩ := actual_geometric_survival p
  have hsum : (∑' j : ℕ, c ^ (j / p.N)) ≠ ∞ := by
    rw [geometric_floor_sum p.N p.N_pos c]
    apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top p.N)
    apply ENNReal.inv_ne_top.mpr
    exact (tsub_pos_iff_lt.mpr hc).ne'
  have hterm : ∀ j : ℕ,
      (∫⁻ y : ℕ → State p, occupationSkeletonCost p y j ∂skeletonLaw p start) ≤
        inverseExitBound p * c ^ (j / p.N) := by
    intro j
    exact (occupationSkeletonCost_mean_bound p start j).trans
      (mul_le_mul_right (actual_survival_floor_bound p c hgeom start j) (inverseExitBound p))
  rw [firstHittingTime_occupation_mean]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left]
  exact (ENNReal.mul_ne_top (inverseExitBound_finite p) hsum).lt_top

private theorem firstHittingTime_toReal_integrable (p : Parameters) (start : State p) :
    Integrable (fun ω : Sample p => (firstHittingTime p ω).toReal) (sampleLaw p start) := by
  exact integrable_toReal_of_lintegral_ne_top (firstHittingTime_measurable p).aemeasurable
    (firstHittingTime_has_finite_mean p start).ne

end
end CurieWeiss.Stochastic.CTMC
