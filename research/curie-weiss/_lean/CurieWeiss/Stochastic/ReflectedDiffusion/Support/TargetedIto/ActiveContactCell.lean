module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ActiveCellCollar
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ContactWitness

/-! Actual regulator cost on strict-active cells. Continuity is required only
on the genuine physical collar, never across auxiliary off-chart caps. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem actual_active_contact_cell_eventually
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (g : ℝ → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hg : ContinuousOn g (Icc (-1-ρ) (b+ρ)))
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ i : Fin (2^n),
      ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W →
      |(g (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)-g (-1))*
        (canonicalCorrection h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
         canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val)|≤
      ε*(canonicalCorrection h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
         canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val) := by
  let Z := canonicalResponseMap h hp z hz f L hf hh W
  have hgu := CompactSpace.uniformContinuous_of_continuous hg.domRestrict
  obtain ⟨δ,hδ,hgmod⟩ := Metric.uniformContinuous_iff.mp hgu ε hε
  have hzu := CompactSpace.uniformContinuous_of_continuous
    (Z.continuous.comp (continuous_subtype_val : Continuous (fun r : Icc (0:ℝ≥0) T => r.val)))
  obtain ⟨η,hη,hzmod⟩ := Metric.uniformContinuous_iff.mp hzu δ hδ
  filter_upwards [canonical_active_dyadic_collar_eventually h hp z hz f L hf hh b hzb W T ρ hρ,
    (actual_dyadic_mesh_tendsto_zero T).eventually (gt_mem_nhds hη)] with n hcollar hn
  intro i hi
  apply canonicalCorrection_contact_cell_bound h hp z hz f L hf hh W
    (dyadicLeft T n i).val ((dyadicLeft T n i).val+dyadicStepWidth T n)
    (le_add_of_nonneg_right zero_le) g ε
  intro r hr
  have hs := hcollar i hi (dyadicLeft T n i).val ⟨le_rfl,le_add_of_nonneg_right zero_le⟩
  have hrZ := hcollar i hi r ⟨hr.1.le,hr.2⟩
  have hrT : r≤T := hr.2.trans (actual_dyadic_right_endpoint_le T n i)
  have hd : dist (dyadicLeft T n i) (⟨r,zero_le,hrT⟩ : Icc (0:ℝ≥0) T)<η := by
    change |((dyadicLeft T n i).val:ℝ)-(r:ℝ)|<η
    have hsr : ((dyadicLeft T n i).val:ℝ)≤(r:ℝ) := by exact_mod_cast hr.1.le
    have hrt : (r:ℝ)≤((dyadicLeft T n i).val:ℝ)+(dyadicStepWidth T n:ℝ) := by
      exact_mod_cast hr.2
    rw [abs_of_nonpos (sub_nonpos.mpr hsr)]
    linarith
  have H := hzmod hd
  change dist (Z (dyadicLeft T n i).val) (Z r)<δ at H
  have hstate : dist (⟨Z (dyadicLeft T n i).val,hs.1.le,hs.2.le⟩ : Icc (-1-ρ) (b+ρ))
      ⟨Z r,hrZ.1.le,hrZ.2.le⟩<δ := H
  have HG := hgmod hstate
  change dist (g (Z (dyadicLeft T n i).val)) (g (Z r))<ε at HG
  exact (show |g (Z (dyadicLeft T n i).val)-g (Z r)|<ε by
    simpa only [Real.dist_eq] using HG).le

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
