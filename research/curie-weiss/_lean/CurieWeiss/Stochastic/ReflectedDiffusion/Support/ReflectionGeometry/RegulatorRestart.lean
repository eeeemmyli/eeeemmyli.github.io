module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.IntervalUniqueness

/-! Private exact restart identity for the actual lower-reflection regulator.
The shifted correction satisfies the actual translated contact-interval
criterion. No condition on Y(0), stochastic law or global SDE is assumed. -/
set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private def restartInput (Y : C(ℝ≥0, ℝ)) (s : ℝ≥0) : C(ℝ≥0, ℝ) :=
  ⟨fun u => Y (s+u) + regulator Y s, by fun_prop⟩

private def restartCorrection (Y : C(ℝ≥0, ℝ)) (s : ℝ≥0) : C(ℝ≥0, ℝ) :=
  ⟨fun u => regulator Y (s+u) - regulator Y s,
    ((regulator_continuous Y).comp (continuous_const.add continuous_id)).sub continuous_const⟩

private theorem restart_balance (Y : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    restartInput Y s u + restartCorrection Y s u = Y (s+u) + regulator Y (s+u) := by
  change (Y (s+u) + regulator Y s) + (regulator Y (s+u) - regulator Y s) = _
  ring

private theorem restartCorrection_zero (Y : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    restartCorrection Y s 0 = 0 := by
  change regulator Y (s+0) - regulator Y s = 0
  rw [add_zero, sub_self]

private theorem restartCorrection_monotone (Y : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Monotone (restartCorrection Y s) := by
  intro a b hab
  have h : regulator Y (s+a) ≤ regulator Y (s+b) :=
    regulator_monotone Y (show s+a ≤ s+b from add_le_add le_rfl hab)
  change regulator Y (s+a) - regulator Y s ≤ regulator Y (s+b) - regulator Y s
  linarith

private theorem restartCorrection_barrier (Y : C(ℝ≥0, ℝ)) (s u : ℝ≥0) :
    -1 ≤ restartInput Y s u + restartCorrection Y s u := by
  rw [restart_balance]
  exact reflected_barrier Y (s+u)

private theorem restartCorrection_contact (Y : C(ℝ≥0, ℝ)) (s a b : ℝ≥0)
    (hab : a ≤ b)
    (hfree : ∀ u ∈ Ioc a b, -1 < restartInput Y s u + restartCorrection Y s u) :
    restartCorrection Y s b = restartCorrection Y s a := by
  have htranslated : ∀ r ∈ Ioc (s+a) (s+b), -1 < Y r + regulator Y r := by
    intro r hr
    have hsa : s ≤ s+a := le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ a from zero_le)
    have hsr : s ≤ r := hsa.trans hr.1.le
    have heq : s+(r-s) = r := add_tsub_cancel_of_le hsr
    have hr' : s+a < s+(r-s) ∧ s+(r-s) ≤ s+b := by simpa only [Set.mem_Ioc, heq] using hr
    have hu : r-s ∈ Ioc a b :=
      ⟨(add_lt_add_iff_left s).mp hr'.1, (add_le_add_iff_left s).mp hr'.2⟩
    have h := hfree (r-s) hu
    rw [restart_balance, heq] at h
    exact h
  have hc := regulator_constant_on_contact_free_interval Y (s+a) (s+b)
    (add_le_add le_rfl hab) htranslated
  change regulator Y (s+b) - regulator Y s = regulator Y (s+a) - regulator Y s
  rw [hc]

private theorem regulator_restart (Y : C(ℝ≥0, ℝ)) (s t : ℝ≥0) :
    regulator (restartInput Y s) t = regulator Y (s+t) - regulator Y s := by
  have h := correction_eq_regulator_of_contact_intervals (restartInput Y s) (restartCorrection Y s)
    (restartCorrection_zero Y s) (restartCorrection_monotone Y s)
    (restartCorrection_barrier Y s) (restartCorrection_contact Y s)
  exact (congrFun h t).symm

private theorem reflection_restart (Y : C(ℝ≥0, ℝ)) (s t : ℝ≥0) :
    restartInput Y s t + regulator (restartInput Y s) t = Y (s+t) + regulator Y (s+t) := by
  rw [regulator_restart]
  change (Y (s+t) + regulator Y s) + (regulator Y (s+t) - regulator Y s) = _
  ring

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
