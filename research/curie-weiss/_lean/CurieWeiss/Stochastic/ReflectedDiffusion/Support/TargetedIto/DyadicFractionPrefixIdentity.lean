module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericRawStoppedDyadicSum
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.IntegerPrefixCutoffIdentity
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericIntegerRefinementIdentity
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicFractionGeometry
set_option autoImplicit false
open Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion StochasticIntegration
noncomputable section

private theorem generic_dyadic_fraction_prefix_identity
    {Ω : Type*} (T : ℝ≥0) (hT : 0<T) (k r n : ℕ) (hk : k≤2^r)
    (τ : Ω → ℝ≥0∞) (H : ℝ≥0 → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) :
    genericRawStoppedDyadicSum T (n+r)
      (fun η => min (τ η) (((k:ℝ≥0)*dyadicStepWidth T r : ℝ≥0):ℝ≥0∞)) (fun q η => H q.val η) W ω=
    (∑ a : Fin (2^n*k),strictStoppedValue ((a.val:ℝ≥0)*dyadicStepWidth T (n+r)) (τ ω)
      (H ((a.val:ℝ≥0)*dyadicStepWidth T (n+r)) ω)*
      (W ω ((a.val:ℝ≥0)*dyadicStepWidth T (n+r)+dyadicStepWidth T (n+r))-
        W ω ((a.val:ℝ≥0)*dyadicStepWidth T (n+r)))) := by
  have hu : 0<dyadicStepWidth T (n+r) := by
    unfold dyadicStepWidth
    exact div_pos hT (pow_pos (by norm_num) _)
  change (∑ a : Fin (2^(n+r)),strictStoppedValue ((a.val:ℝ≥0)*dyadicStepWidth T (n+r))
    (min (τ ω) (((k:ℝ≥0)*dyadicStepWidth T r : ℝ≥0):ℝ≥0∞))
    (H ((a.val:ℝ≥0)*dyadicStepWidth T (n+r)) ω)*
    (W ω ((a.val:ℝ≥0)*dyadicStepWidth T (n+r)+dyadicStepWidth T (n+r))-
      W ω ((a.val:ℝ≥0)*dyadicStepWidth T (n+r))))=_
  rw [←generic_dyadic_fraction_total T k r n]
  exact generic_integer_prefix_cutoff_identity (2^(n+r)) (2^n*k)
    (generic_dyadic_fraction_index_bound k r n hk) _ hu (τ ω) (fun q => H q ω) (W ω)

private theorem generic_dyadic_fraction_coarse_identity
    {Ω : Type*} (T : ℝ≥0) (k r n : ℕ)
    (τ : Ω → ℝ≥0∞) (H : ℝ≥0 → Ω → ℝ) (W : Ω → ContinuousPath) (ω : Ω) :
    genericRawStoppedDyadicSum ((k:ℝ≥0)*dyadicStepWidth T r) n τ (fun q η => H q.val η) W ω=
    (∑ j : Fin (2^n),strictStoppedValue ((j.val:ℝ≥0)*((k:ℝ≥0)*dyadicStepWidth T (n+r))) (τ ω)
      (H ((j.val:ℝ≥0)*((k:ℝ≥0)*dyadicStepWidth T (n+r))) ω)*
      (W ω ((j.val:ℝ≥0)*((k:ℝ≥0)*dyadicStepWidth T (n+r))+(k:ℝ≥0)*dyadicStepWidth T (n+r))-
        W ω ((j.val:ℝ≥0)*((k:ℝ≥0)*dyadicStepWidth T (n+r))))) := by
  change (∑ j : Fin (2^n),strictStoppedValue ((j.val:ℝ≥0)*dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n) (τ ω)
    (H ((j.val:ℝ≥0)*dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n) ω)*
    (W ω ((j.val:ℝ≥0)*dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n+dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n)-
      W ω ((j.val:ℝ≥0)*dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n)))=_
  rw [generic_dyadic_fraction_width]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
