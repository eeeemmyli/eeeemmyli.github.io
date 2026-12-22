module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceResponse
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.RawNaturalAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CanonicalRegulator

/-! Actual source response: Borel measurability, pointwise causality and
raw-natural adaptedness. Valid auxiliary construction witnesses are local
proof data and are absent from every actual response conclusion. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open Lamperti
noncomputable section

private theorem paper_valid_auxiliary_exists (p : Parameters) :
    ∃ L h : ℝ≥0, 0<h ∧ LipschitzWith L (transformedDriftMap p) ∧ 2*(L*h)<1 := by
  obtain ⟨L,hL⟩ := transformedDrift_lipschitz p
  let h : ℝ≥0 := 1/(4*(L+1))
  have hd : (0:ℝ≥0)<4*(L+1) := by positivity
  have hp : 0<h := by dsimp [h]; positivity
  refine ⟨L,h,hp,hL,?_⟩
  dsimp only [h]
  calc
    _ = (2*L)/(4*(L+1)) := by ring
    _ < 1 := (div_lt_one hd).mpr (by
      exact_mod_cast (show (2:ℝ)*(L:ℝ)<4*((L:ℝ)+1) by
        nlinarith [L.coe_nonneg]))

private theorem paperResponseMap_initial (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) : paperResponseMap p i W 0=lampertiChart p (position p i.val) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  rw [paperResponseMap_eq_canonical p i h hp L hf hh W]
  exact canonicalResponse_initial h hp _ _ _ L hf hh W

private theorem paperResponseMap_barrier (p : Parameters) (i : Initial p)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) : -1≤paperResponseMap p i W t := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  rw [paperResponseMap_eq_canonical p i h hp L hf hh W]
  exact canonicalResponse_barrier h hp _ _ _ L hf hh W t

private theorem paperResponseMap_measurable (p : Parameters) (i : Initial p) :
    Measurable (paperResponseMap p i) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  have he : paperResponseMap p i=canonicalResponseMap h hp
      (lampertiChart p (position p i.val)) (paper_transformed_initial_bounds p i).1
      (transformedDriftMap p) L hf hh :=
    funext (paperResponseMap_eq_canonical p i h hp L hf hh)
  rw [he]
  exact canonicalResponseMap_measurable h hp _ _ _ L hf hh

private theorem paperResponseMap_causal (p : Parameters) (i : Initial p)
    (W V : C(ℝ≥0,ℝ)) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    driverRestriction T (paperResponseMap p i W)=driverRestriction T (paperResponseMap p i V) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  rw [paperResponseMap_eq_canonical p i h hp L hf hh W,
    paperResponseMap_eq_canonical p i h hp L hf hh V]
  exact canonicalResponseMap_causal h hp _ _ _ L hf hh W V T hWV

private theorem paperResponseMap_measurable_natural (p : Parameters) (i : Initial p)
    (t : ℝ≥0) : Measurable[actualBrownianNatural t]
      (fun W : C(ℝ≥0,ℝ) => paperResponseMap p i W t) := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  have he : paperResponseMap p i=canonicalResponseMap h hp
      (lampertiChart p (position p i.val)) (paper_transformed_initial_bounds p i).1
      (transformedDriftMap p) L hf hh :=
    funext (paperResponseMap_eq_canonical p i h hp L hf hh)
  rw [he]
  exact canonicalResponse_measurable_natural h hp _ _ _ L hf hh t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
