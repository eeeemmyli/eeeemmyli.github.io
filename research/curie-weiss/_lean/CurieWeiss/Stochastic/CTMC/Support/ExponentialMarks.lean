module

import all CurieWeiss.Stochastic.CTMC.Frozen.MarksMarginal
import all CurieWeiss.Stochastic.CTMC.Frozen.MarksIndependent
import all CurieWeiss.Stochastic.CTMC.Frozen.MarkLawProbability
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Ordinary private proofs for iid exponential marks. Candidate until all evidence checks pass. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private lemma unit_exp_nonpositive_null : unitExponentialLaw (Iic 0) = 0 := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  change expMeasure 1 (Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  norm_num

private lemma marks_positive : ∀ᵐ e ∂markLaw, ∀ n : ℕ, 0 < e n := by
  apply ae_all_iff.mpr
  intro n
  rw [ae_iff]
  change markLaw {e | ¬ 0 < e n} = 0
  have hmap := marks_marginal n
  have heq : markLaw {e | e n ≤ 0} = unitExponentialLaw (Iic 0) := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply n) measurableSet_Iic]
    rfl
  simpa only [not_lt] using heq.trans unit_exp_nonpositive_null

-- Positive mass above1 without ENNReal subtraction algebra.
private lemma unit_exp_above_one_ne_zero : unitExponentialLaw (Ioi 1) ≠ 0 := by
  intro hz
  have hc : unitExponentialLaw (Iic 1) = 1 := by
    have h := measure_union (μ := unitExponentialLaw)
      (disjoint_compl_right : Disjoint (Iic (1:ℝ)) (Iic (1:ℝ))ᶜ)
      measurableSet_Iic.compl
    rw [union_compl_self, measure_univ, compl_Iic, hz, add_zero] at h
    exact h.symm
  have hcdf : cdf unitExponentialLaw 1 = 1 := by
    rw [cdf_eq_real, measureReal_def, hc]
    norm_num
  have hformula := cdf_expMeasure_eq (r := (1:ℝ)) (by norm_num) 1
  change cdf (expMeasure 1) 1 = 1 at hcdf
  norm_num at hformula
  have hp := Real.exp_pos (-1)
  linarith

-- Deterministic argument: a positive sequence with infinitely many terms>1 is nonsummable.
private lemma positive_frequent_tendsto (e : ℕ → ℝ)
    (hp : ∀ n, 0 < e n) (hf : ∃ᶠ n in atTop, 1 < e n) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, e j) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (hp n).le)).mp
  intro hs
  have he : ∀ᶠ n in atTop, e n < 1 :=
    hs.tendsto_atTop_zero.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨n, hn, hle⟩ := (hf.and_eventually he).exists
  exact (lt_asymm hn hle)

private lemma marks_partial_sums_diverge :
    ∀ᵐ e ∂markLaw,
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, e j) atTop atTop := by
  let A : ℕ → Set (ℕ → ℝ) := fun n => {e | 1 < e n}
  have hm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt measurable_const (measurable_pi_apply n)
  have hi : iIndepFun (fun n (e : ℕ → ℝ) => e n) markLaw := by
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x)
      (fun _ => measurable_id)
  have hind : iIndepSet A markLaw := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro s
    exact hi.measure_inter_preimage_eq_mul s (sets := fun _ => Ioi (1:ℝ))
      (fun _ _ => measurableSet_Ioi)
  have hprob : ∀ n, markLaw (A n) = unitExponentialLaw (Ioi 1) := by
    intro n
    rw [← marks_marginal n, Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi]
    rfl
  have hsum : (∑' n, markLaw (A n)) = ∞ := by
    simp_rw [hprob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero unit_exp_above_one_ne_zero
  have hfull := measure_limsup_eq_one hm hind hsum
  have hmeas : MeasurableSet (limsup A atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => hm j
  have hae : ∀ᵐ e ∂markLaw, e ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one hmeas).mpr hfull
  filter_upwards [marks_positive, hae] with e hp hf
  apply positive_frequent_tendsto e hp
  exact mem_limsup_iff_frequently_mem.mp hf


end
end CurieWeiss.Stochastic.CTMC
