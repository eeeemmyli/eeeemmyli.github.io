module

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.OccupationPath
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.ExponentialMoments
import all CurieWeiss.Stochastic.CTMC.Support.ExponentialMarks
import CurieWeiss.Stochastic.CTMC.Frozen.MarksMarginal
import Mathlib.MeasureTheory.Integral.Prod

/-!
Private actual occupation-cost expectation, with independent unit-exponential
marks integrated out. Expectations remain extended nonnegative integrals:
this module does not yet assert finite mean or identify it with a Green sum.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem mark_coordinate_integrable (j : ℕ) :
    Integrable (fun e : ℕ → ℝ => e j) markLaw := by
  have h : Integrable (fun x : ℝ => x) (markLaw.map (fun e => e j)) := by
    rw [marks_marginal]
    exact ProcessTheory.exp_one_integrable
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp h

private theorem mark_coordinate_mean (j : ℕ) :
    (∫ e : ℕ → ℝ, e j ∂markLaw) = 1 := by
  have hmap : (∫ x : ℝ, x ∂markLaw.map (fun e => e j)) =
      ∫ e : ℕ → ℝ, e j ∂markLaw :=
    integral_map (measurable_pi_apply j).aemeasurable measurable_id.aestronglyMeasurable
  rw [← hmap, marks_marginal]
  exact ProcessTheory.exp_one_mean

private theorem mark_coordinate_lintegral (j : ℕ) :
    (∫⁻ e : ℕ → ℝ, ENNReal.ofReal (e j) ∂markLaw) = 1 := by
  have hn : 0 ≤ᵐ[markLaw] (fun e : ℕ → ℝ => e j) :=
    marks_positive.mono fun e he => (he j).le
  calc
    _ = ENNReal.ofReal (∫ e : ℕ → ℝ, e j ∂markLaw) :=
      (ofReal_integral_eq_lintegral_ofReal (mark_coordinate_integrable j) hn).symm
    _ = 1 := by rw [mark_coordinate_mean, ENNReal.ofReal_one]

private def occupationSkeletonCost (p : Parameters) (y : ℕ → State p) (j : ℕ) : ℝ≥0∞ := by
  classical
  exact if Preorder.frestrictLe j y ∈ avoidingPrefix p j then
    ENNReal.ofReal (1 / exitRate p (y j)) else 0

private theorem occupationSkeletonCost_measurable (p : Parameters) (j : ℕ) :
    Measurable (fun y : ℕ → State p => occupationSkeletonCost p y j) := by
  unfold occupationSkeletonCost
  apply Measurable.ite
  · exact (avoidingPrefix_measurable p j).preimage (by fun_prop)
  · have ha : Measurable (exitRate p) := measurable_of_countable _
    exact (measurable_const.div (ha.comp (measurable_pi_apply j))).ennreal_ofReal
  · exact measurable_const

private theorem occupationTerm_product (p : Parameters) (ω : RawSample p) (j : ℕ) :
    occupationTerm p ω j = occupationSkeletonCost p ω.1 j * ENNReal.ofReal (ω.2 j) := by
  classical
  by_cases h : Preorder.frestrictLe j ω.1 ∈ avoidingPrefix p j
  · simp only [occupationTerm, occupationSkeletonCost, if_pos h]
    rw [show ω.2 j / exitRate p (ω.1 j) = (1 / exitRate p (ω.1 j)) * ω.2 j by ring]
    exact ENNReal.ofReal_mul (one_div_nonneg.mpr (exitRate_pos_le p (ω.1 j)).1.le)
  · simp only [occupationTerm, occupationSkeletonCost, if_neg h, zero_mul]

private theorem occupationTerm_driving_mean (p : Parameters) (start : State p) (j : ℕ) :
    (∫⁻ ω : RawSample p, occupationTerm p ω j ∂drivingLaw p start) =
      ∫⁻ y : ℕ → State p, occupationSkeletonCost p y j ∂skeletonLaw p start := by
  calc
    _ = ∫⁻ ω : RawSample p,
        occupationSkeletonCost p ω.1 j * ENNReal.ofReal (ω.2 j)
          ∂(skeletonLaw p start).prod markLaw := by
      unfold drivingLaw
      exact lintegral_congr fun ω => occupationTerm_product p ω j
    _ = (∫⁻ y : ℕ → State p, occupationSkeletonCost p y j ∂skeletonLaw p start) *
        (∫⁻ e : ℕ → ℝ, ENNReal.ofReal (e j) ∂markLaw) :=
      lintegral_prod_mul (μ := skeletonLaw p start) (ν := markLaw)
        (f := fun y : ℕ → State p => occupationSkeletonCost p y j)
        (g := fun e : ℕ → ℝ => ENNReal.ofReal (e j))
        (occupationSkeletonCost_measurable p j).aemeasurable
        (show Measurable (fun e : ℕ → ℝ => ENNReal.ofReal (e j)) from
          (measurable_pi_apply j).ennreal_ofReal).aemeasurable
    _ = _ := by rw [mark_coordinate_lintegral, mul_one]

private theorem occupationTerm_sample_mean (p : Parameters) (start : State p) (j : ℕ) :
    (∫⁻ ω : Sample p, occupationTerm p ω.val j ∂sampleLaw p start) =
      ∫⁻ y : ℕ → State p, occupationSkeletonCost p y j ∂skeletonLaw p start := by
  calc
    _ = ∫⁻ ω : RawSample p, occupationTerm p ω j
        ∂(sampleLaw p start).map (Subtype.val : Sample p → RawSample p) :=
      (lintegral_map (occupationTerm_measurable p j) measurable_subtype_coe).symm
    _ = ∫⁻ ω : RawSample p, occupationTerm p ω j ∂drivingLaw p start := by rw [sampleLaw_map]
    _ = _ := occupationTerm_driving_mean p start j

private theorem firstHittingTime_occupation_mean (p : Parameters) (start : State p) :
    (∫⁻ ω : Sample p, firstHittingTime p ω ∂sampleLaw p start) =
      ∑' j : ℕ, ∫⁻ y : ℕ → State p, occupationSkeletonCost p y j ∂skeletonLaw p start := by
  calc
    _ = ∫⁻ ω : Sample p, ∑' j : ℕ, occupationTerm p ω.val j ∂sampleLaw p start :=
      lintegral_congr_ae (firstHittingTime_occupation_ae p start)
    _ = ∑' j : ℕ, ∫⁻ ω : Sample p, occupationTerm p ω.val j ∂sampleLaw p start :=
      lintegral_tsum fun j =>
        ((occupationTerm_measurable p j).comp measurable_subtype_coe).aemeasurable
    _ = _ := tsum_congr fun j => occupationTerm_sample_mean p start j

private def inverseExitBound (p : Parameters) : ℝ≥0∞ :=
  ∑ i : State p, ENNReal.ofReal (1 / exitRate p i)

private theorem inverseExitBound_finite (p : Parameters) : inverseExitBound p ≠ ∞ := by
  exact ENNReal.sum_ne_top.mpr (fun i hi => ENNReal.ofReal_ne_top)

private theorem inverseExitBound_dominates (p : Parameters) (i : State p) :
    ENNReal.ofReal (1 / exitRate p i) ≤ inverseExitBound p := by
  exact Finset.single_le_sum (fun j hj =>
    show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / exitRate p j) from bot_le) (Finset.mem_univ i)

private theorem occupationSkeletonCost_mean_bound (p : Parameters) (start : State p) (j : ℕ) :
    (∫⁻ y : ℕ → State p, occupationSkeletonCost p y j ∂skeletonLaw p start) ≤
      inverseExitBound p *
        skeletonLaw p start {y | Preorder.frestrictLe j y ∈ avoidingPrefix p j} := by
  classical
  let A : Set (ℕ → State p) := {y | Preorder.frestrictLe j y ∈ avoidingPrefix p j}
  have hA : MeasurableSet A := (avoidingPrefix_measurable p j).preimage (by fun_prop)
  calc
    _ ≤ ∫⁻ y : ℕ → State p, A.indicator (fun _ => inverseExitBound p) y
        ∂skeletonLaw p start := by
      apply lintegral_mono
      intro y
      by_cases h : y ∈ A
      · have hpref : Preorder.frestrictLe j y ∈ avoidingPrefix p j := h
        simp only [occupationSkeletonCost, if_pos hpref, Set.indicator_of_mem h]
        exact inverseExitBound_dominates p (y j)
      · have hpref : ¬ Preorder.frestrictLe j y ∈ avoidingPrefix p j := h
        simp only [occupationSkeletonCost, if_neg hpref, Set.indicator_of_notMem h]
        exact le_rfl
    _ = _ := by rw [lintegral_indicator hA, setLIntegral_const]

end
end CurieWeiss.Stochastic.CTMC
