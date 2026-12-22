module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.ChartRange
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Actual inverse chosen only from admitted unique preimage existence. Complete
characterization, both inverse equations and C1 calculus accompany the choice.
No C2 claim at the projected lower boundary or SDE equivalence is made. -/
set_option autoImplicit false
open CurieWeiss.Physical Filter Set
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private def inverseChart (p : Parameters) (y : ℝ) : ℝ :=
  Classical.choose (lampertiChart_inverse_point_existsUnique p y).exists

private theorem chart_inverseChart (p : Parameters) (y : ℝ) :
    lampertiChart p (inverseChart p y) = y :=
  Classical.choose_spec (lampertiChart_inverse_point_existsUnique p y).exists

private theorem inverseChart_characterization (p : Parameters) (y x : ℝ) :
    x = inverseChart p y ↔ lampertiChart p x = y := by
  constructor
  · intro hx
    rw [hx]
    exact chart_inverseChart p y
  · intro hx
    exact (lampertiChart_strictMono p).injective (hx.trans (chart_inverseChart p y).symm)

private theorem inverseChart_chart (p : Parameters) (x : ℝ) :
    inverseChart p (lampertiChart p x) = x :=
  ((inverseChart_characterization p (lampertiChart p x) x).mpr rfl).symm

private theorem inverseChart_strictMono (p : Parameters) : StrictMono (inverseChart p) := by
  intro y z hyz
  by_contra hn
  have h := (lampertiChart_strictMono p).monotone (le_of_not_gt hn)
  rw [chart_inverseChart, chart_inverseChart] at h
  exact (not_le_of_gt hyz) h

private theorem inverseChart_continuous (p : Parameters) : Continuous (inverseChart p) := by
  let e : ℝ ≃o ℝ :=
    { toFun := lampertiChart p
      invFun := inverseChart p
      left_inv := inverseChart_chart p
      right_inv := chart_inverseChart p
      map_rel_iff' := by intro x y; exact (lampertiChart_strictMono p).le_iff_le }
  exact e.symm.continuous

private theorem inverseChart_hasDerivAt (p : Parameters) (y : ℝ) :
    HasDerivAt (inverseChart p)
      (Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection (inverseChart p y)) / (p.N : ℝ))) y := by
  have hp := projected_noise_everywhere_positive p (inverseChart p y)
  have h := HasDerivAt.of_local_left_inverse (inverseChart_continuous p).continuousAt
    (lampertiChart_hasDerivAt p (inverseChart p y)) (inv_ne_zero hp.ne')
    (Eventually.of_forall (chart_inverseChart p))
  simpa only [inv_inv] using h

private theorem inverseChart_contDiff_one (p : Parameters) : ContDiff ℝ 1 (inverseChart p) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun y => (inverseChart_hasDerivAt p y).differentiableAt, ?_⟩
  have he : deriv (inverseChart p) = fun y =>
      Real.sqrt (2 * CurieWeiss.exactAmplitude p.N (beta p) (sourceProjection (inverseChart p y)) / (p.N : ℝ)) :=
    funext (fun y => (inverseChart_hasDerivAt p y).deriv)
  rw [he]
  obtain ⟨C,hC⟩ := actual_projected_noise_lipschitz p
  simpa only [Function.comp_def] using hC.continuous.comp (inverseChart_continuous p)

private theorem inverseChart_left (p : Parameters) : inverseChart p (-1) = -1 := by
  have h := inverseChart_chart p (-1)
  rwa [lampertiChart_left] at h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
