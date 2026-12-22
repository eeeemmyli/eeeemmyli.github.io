module

import all CurieWeiss.StochasticResearch.InitialBoundary
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.LocalReflectedExistence

/-! Exact manuscript initial/absorbing coordinates, all nearest-state ties,
and ORIGINAL inverse-chart range. No growth condition or capped-process
replacement is introduced. -/
set_option autoImplicit false
open Set CurieWeiss.Physical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paper_initial_mem (p : Parameters) (i : Initial p) :
    position p i.val∈Icc (-1:ℝ) 0 := by
  refine ⟨(position_bounds p i.val).1,?_⟩
  have hi := CurieWeiss.StochasticResearch.initial_le_target p i
  rcases lt_or_eq_of_le hi with hi | hi
  · exact ((position_neg_iff_lt_b p i.val).mpr hi).le
  · exact (CurieWeiss.StochasticResearch.position_at_target p i.val hi).le

private theorem paper_transformed_initial_bounds (p : Parameters) (i : Initial p) :
    -1≤lampertiChart p (position p i.val) ∧ lampertiChart p (position p i.val)≤lampertiChart p 0 := by
  have hi := paper_initial_mem p i
  have hlo := (lampertiChart_strictMono p).monotone hi.1
  rw [lampertiChart_left] at hlo
  exact ⟨hlo,(lampertiChart_strictMono p).monotone hi.2⟩

private theorem paper_transformed_target_above_lower (p : Parameters) :
    -1<lampertiChart p 0 := by
  have H := lampertiChart_strictMono p (show (-1:ℝ)<0 by norm_num)
  rwa [lampertiChart_left] at H

private theorem paper_inverse_stopped_range (p : Parameters) (y : ℝ)
    (hy : y∈Icc (-1:ℝ) (lampertiChart p 0)) : inverseChart p y∈Icc (-1:ℝ) 0 := by
  have hlo := (inverseChart_strictMono p).monotone hy.1
  have hhi := (inverseChart_strictMono p).monotone hy.2
  rw [inverseChart_left] at hlo
  rw [inverseChart_chart p 0] at hhi
  exact ⟨hlo,hhi⟩

private theorem paper_inverse_initial (p : Parameters) (i : Initial p) :
    inverseChart p (lampertiChart p (position p i.val))=position p i.val :=
  inverseChart_chart p _

private theorem paper_inverse_equality_target (p : Parameters) (y : ℝ) :
    inverseChart p y=0 ↔ y=lampertiChart p 0 := by
  constructor
  · intro hy
    have H := congrArg (lampertiChart p) hy
    rw [chart_inverseChart] at H
    exact H
  · rintro rfl
    exact inverseChart_chart p 0

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
