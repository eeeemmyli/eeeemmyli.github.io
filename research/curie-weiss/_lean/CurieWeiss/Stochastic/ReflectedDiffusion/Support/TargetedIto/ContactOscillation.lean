module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ContactWitness
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Actual uniform small-cell contact cost on each fixed continuous path.
Continuity is required only along the observed compact time interval, not for
an auxiliary inverse derivative across its off-domain caps. No expectation of
K_T or parameter-uniform pathwise modulus is asserted. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem canonicalCorrection_uniform_contact_cell_cost
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (g : ℝ → ℝ)
    (hG : ContinuousOn (fun r : ℝ≥0 => g (canonicalResponseMap h hp z hz f L hf hh W r)) (Icc 0 T)) :
    ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ s t : ℝ≥0, s≤t → t≤T →
      (t:ℝ)-(s:ℝ)<δ →
      |(g (canonicalResponseMap h hp z hz f L hf hh W s)-g (-1))*
        (canonicalCorrection h hp z hz f L hf hh W t-
          canonicalCorrection h hp z hz f L hf hh W s)| ≤
        ε*(canonicalCorrection h hp z hz f L hf hh W t-
          canonicalCorrection h hp z hz f L hf hh W s) := by
  have hu := CompactSpace.uniformContinuous_of_continuous hG.domRestrict
  intro ε hε
  obtain ⟨δ,hδ,hcost⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t hst ht hmesh
  apply canonicalCorrection_contact_cell_bound h hp z hz f L hf hh W s t hst g ε
  intro r hr
  have hsT : s≤T := hst.trans ht
  have hrT : r≤T := hr.2.trans ht
  have hd : dist (⟨s,zero_le,hsT⟩ : Icc 0 T) ⟨r,zero_le,hrT⟩ < δ := by
    change |(s:ℝ)-(r:ℝ)| < δ
    have hsr : (s:ℝ)≤(r:ℝ) := by exact_mod_cast hr.1.le
    have hrt : (r:ℝ)≤(t:ℝ) := by exact_mod_cast hr.2
    rw [abs_of_nonpos (sub_nonpos.mpr hsr)]
    linarith
  have H := hcost hd
  change dist (g (canonicalResponseMap h hp z hz f L hf hh W s))
    (g (canonicalResponseMap h hp z hz f L hf hh W r)) < ε at H
  exact (show |g (canonicalResponseMap h hp z hz f L hf hh W s)-
    g (canonicalResponseMap h hp z hz f L hf hh W r)| < ε by
      simpa only [Real.dist_eq] using H).le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
