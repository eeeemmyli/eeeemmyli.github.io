module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedPath
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Actual strict-active cells stay in an arbitrarily small ambient collar of
 the physical stopped interval when the mesh is small. This includes the final
 crossing cell. No C2 regularity of an auxiliary capped inverse outside its
 genuine open chart, nor almost-sure finite hitting, is assumed. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem canonical_active_cell_collar
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (ρ : ℝ) (hρ : 0<ρ) :
    ∃ δ : ℝ,0<δ ∧ ∀ s t : ℝ≥0,s≤t → t≤T → (t:ℝ)-(s:ℝ)<δ →
      (s:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W →
      ∀ r∈Icc s t,canonicalResponseMap h hp z hz f L hf hh W r∈Ioo (-1-ρ) (b+ρ) := by
  let Z := canonicalResponseMap h hp z hz f L hf hh W
  have hu := CompactSpace.uniformContinuous_of_continuous
    (Z.continuous.comp (continuous_subtype_val : Continuous (fun r : Icc (0:ℝ≥0) T => r.val)))
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu ρ hρ
  refine ⟨δ,hδ,?_⟩
  intro s t hst ht hmesh hactive r hr
  have hsT : s≤T := hst.trans ht
  have hrT : r≤T := hr.2.trans ht
  have hsZ : Z s∈Icc (-1) b := by
    have he := canonicalStoppedPath_before h hp z hz f L hf hh b W s hactive.le
    constructor
    · exact canonicalResponse_barrier h hp z hz f L hf hh W s
    · rw [←he]
      exact canonicalStoppedPath_upper h hp z hz f L hf hh b hzb W s
  have hd : dist (⟨r,zero_le,hrT⟩ : Icc (0:ℝ≥0) T) ⟨s,zero_le,hsT⟩<δ := by
    change |(r:ℝ)-(s:ℝ)|<δ
    have hsr : (s:ℝ)≤(r:ℝ) := by exact_mod_cast hr.1
    have hrt : (r:ℝ)≤(t:ℝ) := by exact_mod_cast hr.2
    rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
    linarith
  have H := hmod hd
  change dist (Z r) (Z s)<ρ at H
  rw [Real.dist_eq,abs_lt] at H
  constructor <;> dsimp [Z] at * <;> linarith [hsZ.1,hsZ.2,H.1,H.2]

private theorem canonical_active_dyadic_collar_eventually
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (ρ : ℝ) (hρ : 0<ρ) :
    ∀ᶠ n : ℕ in atTop,∀ i : Fin (2^n),
      ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W →
      ∀ r∈Icc (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n),
        canonicalResponseMap h hp z hz f L hf hh W r∈Ioo (-1-ρ) (b+ρ) := by
  obtain ⟨δ,hδ,hcell⟩ := canonical_active_cell_collar h hp z hz f L hf hh b hzb W T ρ hρ
  filter_upwards [(actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hδ)] with n hn
  intro i hi
  apply hcell (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n)
    (le_add_of_nonneg_right zero_le) (actual_dyadic_right_endpoint_le T n i)
  · rw [NNReal.coe_add,add_sub_cancel_left]
    exact hn
  · exact hi

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
