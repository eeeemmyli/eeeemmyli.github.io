module

public import CurieWeiss.Canonical.Pilot.Normalization
public import CurieWeiss.Canonical.Pilot.NearestState
public import CurieWeiss.PhaseSymmetry
public import CurieWeiss.PhaseGauge

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
open MeasureTheory

def diffusionPotentialSlope (p : Parameters) (x : ℝ) : ℝ :=
  -CurieWeiss.exactDrift p.N (beta p) x / CurieWeiss.exactAmplitude p.N (beta p) x

/-- Actual inner Green mass density; GD retains the external factor N. -/
def diffusionInnerMassDensity (p : Parameters) (x : ℝ) : ℝ :=
  (CurieWeiss.exactAmplitude p.N (beta p) x)⁻¹ *
    Real.exp (-((p.N : ℝ) * CurieWeiss.exactPotential p.N (beta p) x))

def diffusionScaleDensity (p : Parameters) (x : ℝ) : ℝ :=
  Real.exp ((p.N : ℝ) * CurieWeiss.exactPotential p.N (beta p) x)

/-- The same inner mass density after the exact cosh gauge. -/
def diffusionAdjustedInnerMassDensity (p : Parameters) (x : ℝ) : ℝ :=
  (CurieWeiss.exactAmplitude p.N (beta p) x * Real.cosh (beta p * x))⁻¹ *
    Real.exp (-((p.N : ℝ) *
      CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) x))

def diffusionAdjustedScaleDensity (p : Parameters) (x : ℝ) : ℝ :=
  Real.cosh (beta p * x) *
    Real.exp ((p.N : ℝ) *
      CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) x)

/-- Accumulated inner mass, before the external factor N in GD. -/
def diffusionInnerMassPrimitive (p : Parameters) (y : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..y, diffusionInnerMassDensity p x

def diffusionGreenIntegrand (p : Parameters) (y : ℝ) : ℝ :=
  diffusionScaleDensity p y * diffusionInnerMassPrimitive p y

theorem WD_eq_integral (p : Parameters) :
    WD p = ∫ x in (-1 : ℝ)..0, diffusionAdjustedInnerMassDensity p x := rfl

theorem RD_eq_integral (p : Parameters) (i : Initial p) :
    RD p i = (p.N : ℝ) *
      ∫ x in position p i.val..0, diffusionAdjustedScaleDensity p x := rfl

theorem GD_eq_integral (p : Parameters) (i : Initial p) :
    GD p i = (p.N : ℝ) * ∫ y in position p i.val..0, diffusionGreenIntegrand p y := rfl

theorem exactDrift_continuous (p : Parameters) :
    Continuous (CurieWeiss.exactDrift p.N (beta p)) :=
  CurieWeiss.continuous_exactDrift p.N (beta p)

theorem exactAmplitude_continuous (p : Parameters) :
    Continuous (CurieWeiss.exactAmplitude p.N (beta p)) :=
  CurieWeiss.continuous_exactAmplitude p.N (beta p)

theorem exactAmplitude_pos_on (p : Parameters) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 < CurieWeiss.exactAmplitude p.N (beta p) x :=
  CurieWeiss.exactAmplitude_pos p.N (beta p) x p.N_pos hx.1 hx.2

theorem diffusionPotentialSlope_continuousOn (p : Parameters) :
    ContinuousOn (diffusionPotentialSlope p) (Icc (-1 : ℝ) 1) :=
  CurieWeiss.continuousOn_exactPotentialSlope p.N (beta p) p.N_pos

theorem exactPotential_continuousOn (p : Parameters) :
    ContinuousOn (CurieWeiss.exactPotential p.N (beta p)) (Icc (-1 : ℝ) 1) := by
  have hi : IntervalIntegrable (diffusionPotentialSlope p) volume (-1 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (diffusionPotentialSlope_continuousOn p)
  have hzero : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  unfold CurieWeiss.exactPotential
  simpa only [diffusionPotentialSlope,
    uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
    (intervalIntegral.continuousOn_primitive_interval' hi hzero)

theorem physicalCosh_continuous (p : Parameters) :
    Continuous (fun x : ℝ => Real.cosh (beta p * x)) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)

theorem exactAdjustedPotential_continuousOn (p : Parameters) :
    ContinuousOn
      (CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)))
      (Icc (-1 : ℝ) 1) := by
  unfold CurieWeiss.adjustedPotential
  exact (exactPotential_continuousOn p).sub
    (((physicalCosh_continuous p).log (fun x => ne_of_gt (Real.cosh_pos _))).continuousOn.div_const _)

theorem diffusionInnerMassDensity_pos (p : Parameters) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 < diffusionInnerMassDensity p x :=
  mul_pos (inv_pos.mpr (exactAmplitude_pos_on p hx)) (Real.exp_pos _)

theorem diffusionScaleDensity_pos (p : Parameters) (x : ℝ) :
    0 < diffusionScaleDensity p x := Real.exp_pos _

theorem diffusionAdjustedInnerMassDensity_pos (p : Parameters) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < diffusionAdjustedInnerMassDensity p x :=
  mul_pos (inv_pos.mpr (mul_pos (exactAmplitude_pos_on p hx) (Real.cosh_pos _)))
    (Real.exp_pos _)

theorem diffusionAdjustedScaleDensity_pos (p : Parameters) (x : ℝ) :
    0 < diffusionAdjustedScaleDensity p x :=
  mul_pos (Real.cosh_pos _) (Real.exp_pos _)

theorem diffusionInnerMassDensity_continuousOn (p : Parameters) :
    ContinuousOn (diffusionInnerMassDensity p) (Icc (-1 : ℝ) 1) := by
  unfold diffusionInnerMassDensity
  exact ((exactAmplitude_continuous p).continuousOn.inv₀
    (fun x hx => ne_of_gt (exactAmplitude_pos_on p hx))).mul
    ((continuousOn_const.mul (exactPotential_continuousOn p)).neg.rexp)

theorem diffusionScaleDensity_continuousOn (p : Parameters) :
    ContinuousOn (diffusionScaleDensity p) (Icc (-1 : ℝ) 1) := by
  unfold diffusionScaleDensity
  exact (continuousOn_const.mul (exactPotential_continuousOn p)).rexp

theorem diffusionAdjustedInnerMassDensity_continuousOn (p : Parameters) :
    ContinuousOn (diffusionAdjustedInnerMassDensity p) (Icc (-1 : ℝ) 1) := by
  unfold diffusionAdjustedInnerMassDensity
  exact (((exactAmplitude_continuous p).continuousOn.mul
    (physicalCosh_continuous p).continuousOn).inv₀
      (fun x hx => ne_of_gt (mul_pos (exactAmplitude_pos_on p hx) (Real.cosh_pos _)))).mul
    ((continuousOn_const.mul (exactAdjustedPotential_continuousOn p)).neg.rexp)

theorem diffusionAdjustedScaleDensity_continuousOn (p : Parameters) :
    ContinuousOn (diffusionAdjustedScaleDensity p) (Icc (-1 : ℝ) 1) := by
  unfold diffusionAdjustedScaleDensity
  exact (physicalCosh_continuous p).continuousOn.mul
    ((continuousOn_const.mul (exactAdjustedPotential_continuousOn p)).rexp)

theorem diffusionInnerMassDensity_intervalIntegrable (p : Parameters) {l r : ℝ}
    (hl : l ∈ Icc (-1 : ℝ) 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (diffusionInnerMassDensity p) volume l r :=
  ((diffusionInnerMassDensity_continuousOn p).mono (uIcc_subset_Icc hl hr)).intervalIntegrable

theorem GD_inner_intervalIntegrable (p : Parameters) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (diffusionInnerMassDensity p) volume (-1 : ℝ) y :=
  diffusionInnerMassDensity_intervalIntegrable p (by norm_num) hy

theorem WD_intervalIntegrable (p : Parameters) :
    IntervalIntegrable (diffusionAdjustedInnerMassDensity p) volume (-1 : ℝ) 0 :=
  ((diffusionAdjustedInnerMassDensity_continuousOn p).mono
    (uIcc_subset_Icc (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))).intervalIntegrable

theorem RD_intervalIntegrable (p : Parameters) (i : Initial p) :
    IntervalIntegrable (diffusionAdjustedScaleDensity p) volume (position p i.val) 0 :=
  ((diffusionAdjustedScaleDensity_continuousOn p).mono
    (uIcc_subset_Icc (position_bounds p i.val) (by norm_num))).intervalIntegrable

theorem diffusionInnerMassPrimitive_continuousOn (p : Parameters) :
    ContinuousOn (diffusionInnerMassPrimitive p) (Icc (-1 : ℝ) 1) := by
  have hi : IntervalIntegrable (diffusionInnerMassDensity p) volume (-1 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (diffusionInnerMassDensity_continuousOn p)
  have hleft : (-1 : ℝ) ∈ uIcc (-1 : ℝ) 1 := left_mem_uIcc
  unfold diffusionInnerMassPrimitive
  simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
    (intervalIntegral.continuousOn_primitive_interval' hi hleft)

theorem diffusionGreenIntegrand_continuousOn (p : Parameters) :
    ContinuousOn (diffusionGreenIntegrand p) (Icc (-1 : ℝ) 1) :=
  (diffusionScaleDensity_continuousOn p).mul (diffusionInnerMassPrimitive_continuousOn p)

theorem GD_outer_intervalIntegrable (p : Parameters) (i : Initial p) :
    IntervalIntegrable (diffusionGreenIntegrand p) volume (position p i.val) 0 :=
  ((diffusionGreenIntegrand_continuousOn p).mono
    (uIcc_subset_Icc (position_bounds p i.val) (by norm_num))).intervalIntegrable

theorem diffusionInnerMassPrimitive_nonneg (p : Parameters) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : 0 ≤ diffusionInnerMassPrimitive p y := by
  apply intervalIntegral.integral_nonneg hy.1
  intro x hx
  exact (diffusionInnerMassDensity_pos p ⟨hx.1, hx.2.trans hy.2⟩).le

theorem diffusionInnerMassPrimitive_pos (p : Parameters) {y : ℝ}
    (hy0 : -1 < y) (hy1 : y ≤ 1) : 0 < diffusionInnerMassPrimitive p y := by
  apply intervalIntegral.integral_pos hy0
  · exact (diffusionInnerMassDensity_continuousOn p).mono
      (fun x hx => ⟨hx.1, hx.2.trans hy1⟩)
  · intro x hx
    exact (diffusionInnerMassDensity_pos p ⟨hx.1.le, hx.2.trans hy1⟩).le
  · exact ⟨y, ⟨hy0.le, le_rfl⟩, diffusionInnerMassDensity_pos p ⟨hy0.le, hy1⟩⟩

theorem WD_pos (p : Parameters) : 0 < WD p := by
  change 0 < ∫ x in (-1 : ℝ)..0, diffusionAdjustedInnerMassDensity p x
  apply intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 0)
  · exact (diffusionAdjustedInnerMassDensity_continuousOn p).mono
      (fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩)
  · intro x hx
    exact (diffusionAdjustedInnerMassDensity_pos p ⟨hx.1.le, hx.2.trans (by norm_num)⟩).le
  · exact ⟨0, by norm_num, diffusionAdjustedInnerMassDensity_pos p (by norm_num)⟩

theorem RD_pos (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : 0 < RD p i := by
  change 0 < (p.N : ℝ) *
    ∫ x in position p i.val..0, diffusionAdjustedScaleDensity p x
  apply mul_pos (N_cast_pos p)
  apply intervalIntegral.integral_pos (initial_position_neg p i hK)
  · exact (diffusionAdjustedScaleDensity_continuousOn p).mono
      (fun x hx => ⟨(position_bounds p i.val).1.trans hx.1, hx.2.trans (by norm_num)⟩)
  · intro x _
    exact (diffusionAdjustedScaleDensity_pos p x).le
  · exact ⟨0, ⟨(initial_position_neg p i hK).le, le_rfl⟩,
      diffusionAdjustedScaleDensity_pos p 0⟩

theorem GD_pos (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : 0 < GD p i := by
  change 0 < (p.N : ℝ) * ∫ y in position p i.val..0, diffusionGreenIntegrand p y
  apply mul_pos (N_cast_pos p)
  apply intervalIntegral.integral_pos (initial_position_neg p i hK)
  · exact (diffusionGreenIntegrand_continuousOn p).mono
      (fun x hx => ⟨(position_bounds p i.val).1.trans hx.1, hx.2.trans (by norm_num)⟩)
  · intro y hy
    exact mul_nonneg (diffusionScaleDensity_pos p y).le
      (diffusionInnerMassPrimitive_nonneg p
        ⟨(position_bounds p i.val).1.trans hy.1.le, hy.2.trans (by norm_num)⟩)
  · refine ⟨0, ⟨(initial_position_neg p i hK).le, le_rfl⟩, ?_⟩
    exact mul_pos (diffusionScaleDensity_pos p 0)
      (diffusionInnerMassPrimitive_pos p (by norm_num) (by norm_num))

theorem normalizedWeight_pos (p : Parameters) (k : ℕ) (hk : k ≤ p.N) :
    0 < h p / Cnormal p * CurieWeiss.stateWeight p.N k (beta p) :=
  mul_pos (normalized_speed_factor_pos p) (CurieWeiss.stateWeight_pos p.N k (beta p) hk)

theorem normalizedResistance_pos (p : Parameters) (k : ℕ) (hk : k < p.N) :
    0 < Cnormal p / h p * CurieWeiss.edgeResistance p.N k (beta p) :=
  mul_pos (normalized_scale_factor_pos p) (CurieWeiss.edgeResistance_pos p.N k (beta p) hk)

theorem omega_pos (p : Parameters) (k : State p) : 0 < omega p k :=
  normalizedWeight_pos p k.val (Nat.le_of_lt_succ k.isLt)

theorem rho_pos (p : Parameters) (k : Edge p) : 0 < rho p k :=
  normalizedResistance_pos p k.val k.isLt

theorem normalizedPrefixMass_pos (p : Parameters) (k : ℕ) (hk : k ≤ p.N) :
    0 < ∑ j ∈ Finset.range (k + 1),
      h p / Cnormal p * CurieWeiss.stateWeight p.N j (beta p) := by
  apply Finset.sum_pos
  · intro j hj
    exact normalizedWeight_pos p j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk)
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

theorem WJ_pos (p : Parameters) : 0 < WJ p := by
  unfold WJ
  apply Finset.sum_pos
  · intro k hk
    exact normalizedWeight_pos p k
      ((Finset.mem_range.mp hk).le.trans (Nat.div_le_self p.N 2))
  · exact ⟨0, Finset.mem_range.mpr (b_pos p)⟩

theorem RJ_pos (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : 0 < RJ p i := by
  unfold RJ
  apply Finset.sum_pos
  · intro k hk
    exact normalizedResistance_pos p k
      ((Finset.mem_Ico.mp hk).2.trans_le (Nat.div_le_self p.N 2))
  · exact ⟨i.val.val, Finset.mem_Ico.mpr ⟨le_rfl, initial_lt_b p i hK⟩⟩

theorem GJ_pos (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : 0 < GJ p i := by
  unfold GJ
  apply Finset.sum_pos
  · intro k hk
    have hkN : k < p.N := (Finset.mem_Ico.mp hk).2.trans_le (Nat.div_le_self p.N 2)
    exact mul_pos (normalizedResistance_pos p k hkN) (normalizedPrefixMass_pos p k hkN.le)
  · exact ⟨i.val.val, Finset.mem_Ico.mpr ⟨le_rfl, initial_lt_b p i hK⟩⟩

theorem WD_ne_zero (p : Parameters) : WD p ≠ 0 := ne_of_gt (WD_pos p)
theorem WJ_ne_zero (p : Parameters) : WJ p ≠ 0 := ne_of_gt (WJ_pos p)
theorem RD_ne_zero (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : RD p i ≠ 0 :=
  ne_of_gt (RD_pos p i hK)
theorem RJ_ne_zero (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : RJ p i ≠ 0 :=
  ne_of_gt (RJ_pos p i hK)
theorem GD_ne_zero (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : GD p i ≠ 0 :=
  ne_of_gt (GD_pos p i hK)
theorem GJ_ne_zero (p : Parameters) (i : Initial p) (hK : 1 ≤ K p) : GJ p i ≠ 0 :=
  ne_of_gt (GJ_pos p i hK)

theorem diffusionInnerMassDensity_gauge (p : Parameters) (x : ℝ) :
    diffusionInnerMassDensity p x = diffusionAdjustedInnerMassDensity p x :=
  CurieWeiss.speed_density_gauge p.N (beta p)
    (CurieWeiss.exactAmplitude p.N (beta p)) (CurieWeiss.exactPotential p.N (beta p)) x p.N_pos

theorem diffusionScaleDensity_gauge (p : Parameters) (x : ℝ) :
    diffusionScaleDensity p x = diffusionAdjustedScaleDensity p x :=
  CurieWeiss.scale_density_gauge p.N (beta p)
    (CurieWeiss.exactPotential p.N (beta p)) x p.N_pos

theorem GD_gauge (p : Parameters) (i : Initial p) :
    GD p i = (p.N : ℝ) *
      ∫ y in position p i.val..0, diffusionAdjustedScaleDensity p y *
        (∫ x in (-1 : ℝ)..y, diffusionAdjustedInnerMassDensity p x) :=
  CurieWeiss.green_integral_gauge p.N (beta p)
    (CurieWeiss.exactAmplitude p.N (beta p)) (CurieWeiss.exactPotential p.N (beta p))
    (position p i.val) p.N_pos

theorem negative_well_phases (p : Parameters) :
    CurieWeiss.entropyPotential (beta p) (-s p) = wellF p ∧
    CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) (-s p) =
      wellU p ∧
    CurieWeiss.exactPotential p.N (beta p) (-s p) =
      CurieWeiss.exactPotential p.N (beta p) (s p) := by
  exact ⟨CurieWeiss.entropyPotential_even (beta p) (s p),
    CurieWeiss.exactAdjustedPotential_even p.N (beta p) (s p),
    CurieWeiss.exactPotential_even p.N (beta p) (s p)⟩
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Physical
