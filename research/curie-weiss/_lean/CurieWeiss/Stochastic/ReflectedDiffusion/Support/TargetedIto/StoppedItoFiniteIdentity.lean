module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedContactLimit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.RawWeightedVariation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedTaylorRemainder
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawQuadraticVariation

/-! Exact finite stopped Ito decomposition for the actual reflected response.
This is algebra before any limiting argument; no Ito identity is a premise.
Strict raw derivatives are rewritten from the actual stopped path only on
active cells. No global cap differentiability or probability premise. -/
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem actual_stopped_Ito_finite_identity
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (b : ℝ) (F : ℝ → ℝ) (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) :
    (∑ i : Fin (2^n),if ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W then
      F (canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n))-
        F (canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val) else 0)=
    actualRawStoppedDyadicSum T n (canonicalEqualityHit h hp z hz f L hf hh b)
      (fun t V => deriv F (canonicalStoppedPath h hp z hz f L hf hh b V t.val)) W+
    (∑ i : Fin (2^n),strictStoppedValue (dyadicLeft T n i).val
      (canonicalEqualityHit h hp z hz f L hf hh b W)
      (deriv F (canonicalStoppedPath h hp z hz f L hf hh b W (dyadicLeft T n i).val))*
      (canonicalDriftPart h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val))+
    actualStoppedContactSum h hp z hz f L hf hh b (deriv F) W T n+
    (actualRawStoppedDyadicQVSum T n (canonicalEqualityHit h hp z hz f L hf hh b)
      (fun t V => deriv (deriv F) (canonicalStoppedPath h hp z hz f L hf hh b V t.val)) W+
      (∑ i : Fin (2^n),strictStoppedValue (dyadicLeft T n i).val
        (canonicalEqualityHit h hp z hz f L hf hh b W)
        (deriv (deriv F) (canonicalStoppedPath h hp z hz f L hf hh b W (dyadicLeft T n i).val))*
          (dyadicStepWidth T n:ℝ))+
      actualRawStoppedResponseNoiseCorrection h hp z hz f L hf hh T
        (canonicalEqualityHit h hp z hz f L hf hh b)
        (fun t V => deriv (deriv F) (canonicalStoppedPath h hp z hz f L hf hh b V t.val)) n W)/2+
    actualStoppedTaylorRemainder h hp z hz f L hf hh b F W T n := by
  unfold actualRawStoppedDyadicSum actualStoppedContactSum actualRawStoppedDyadicQVSum
    actualRawStoppedResponseNoiseCorrection actualStoppedTaylorRemainder
  simp only [Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold strictStoppedValue
  by_cases H : ((dyadicLeft T n i).val:ℝ≥0∞)<canonicalEqualityHit h hp z hz f L hf hh b W
  · simp only [if_pos H]
    rw [canonicalStoppedPath_before h hp z hz f L hf hh b W (dyadicLeft T n i).val H.le]
    have hd : canonicalResponseMap h hp z hz f L hf hh W
        ((dyadicLeft T n i).val+dyadicStepWidth T n)-
        canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val=
      (W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val)+
      (canonicalDriftPart h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val)+
      (canonicalCorrection h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
       canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val) := by
      rw [canonicalResponse_noise_decomposition,canonicalResponse_noise_decomposition]
      simp only [canonicalFiniteVariation,ContinuousMap.add_apply]
      ring
    rw [hd]
    ring
  · simp only [if_neg H,zero_mul,zero_add,zero_div]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
