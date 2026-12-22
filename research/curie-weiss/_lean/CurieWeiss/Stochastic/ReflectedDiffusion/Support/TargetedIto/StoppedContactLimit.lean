module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedContactError
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.StoppedDyadicTelescoping

/-! Actual stopped regulator coefficient limit, using the strict prefix
endpoint estimate and the proved active-collar error, never EK integrability. -/
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualStoppedContactSum
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (g : ℝ → ℝ) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
    g (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)*
      (canonicalCorrection h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val)
    else 0

private theorem actualStoppedContactSum_tendsto
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (hzb : z≤b) (g : ℝ → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hg : ContinuousOn g (Icc (-1-ρ) (b+ρ)))
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    Tendsto (actualStoppedContactSum h hp z hz f L hf hh b g W T) atTop
      (𝓝 (g (-1)*canonicalCorrection h hp z hz f L hf hh W
        (boundedStopClock (canonicalEqualityHit h hp z hz f L hf hh b W) T))) := by
  let K := canonicalCorrection h hp z hz f L hf hh W
  let τ := canonicalEqualityHit h hp z hz f L hf hh b W
  have hK := actual_stopped_dyadic_increment_tendsto K T τ
  have hzK : K 0=0 := canonicalCorrection_initial h hp z hz f L hf hh W
  rw [hzK,sub_zero] at hK
  have hE := actualStrictContactError_tendsto_zero h hp z hz f L hf hh b hzb g ρ hρ hg W T
  have hm := hE.add ((tendsto_const_nhds (x := g (-1))).mul hK)
  have he : actualStoppedContactSum h hp z hz f L hf hh b g W T=
      (fun n => actualStrictContactError h hp z hz f L hf hh b g W T n+
        g (-1)*(∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<τ then
          K ((dyadicLeft T n i).val+dyadicStepWidth T n)-K (dyadicLeft T n i).val else 0)) := by
    funext n
    unfold actualStoppedContactSum actualStrictContactError
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases H : ((dyadicLeft T n i).val:ℝ≥0∞)<τ
    · dsimp only [τ,K] at H ⊢
      simp only [if_pos H]
      ring
    · dsimp only [τ,K] at H ⊢
      simp only [if_neg H,mul_zero,zero_add]
  rw [he]
  simpa only [zero_add] using hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
