module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.HorizonPicard

/-!
Private deterministic dependence on the actual compact-horizon driving
path. The local contraction hypothesis is solver infrastructure, not an
additional manuscript stochastic assumption. Fixed points in the bound
are precisely fixed points of the actual reflected drift Picard map.
-/
set_option autoImplicit false
open Set Function
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem horizonPicard_driving_dist (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W V Y : C(Icc 0 T, ℝ)) :
    dist (horizonPicard T f W Y) (horizonPicard T f V Y) ≤ (2 : ℝ)*dist W V := by
  calc
    _ ≤ (2 : ℝ)*dist (W + horizonPrimitive T f Y) (V + horizonPrimitive T f Y) :=
      (horizonReflection_lipschitz T).dist_le_mul _ _
    _ = _ := by rw [dist_add_right]

private theorem horizonPicard_driving_lipschitz (T : ℝ≥0) (f : C(ℝ, ℝ))
    (Y : C(Icc 0 T, ℝ)) :
    LipschitzWith 2 (fun W : C(Icc 0 T, ℝ) => horizonPicard T f W Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro W V
  exact horizonPicard_driving_dist T f W V Y

private theorem horizonPicard_fixed_driving_dist (T : ℝ≥0) (f : C(ℝ, ℝ))
    (W V Y Z : C(Icc 0 T, ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f)
    (hT : 2*(L*T) < 1)
    (hY : horizonPicard T f W Y = Y) (hZ : horizonPicard T f V Z = Z) :
    dist Y Z ≤ ((2 : ℝ)*dist W V) / (1 - 2*(L : ℝ)*(T : ℝ)) := by
  have hc : ContractingWith (2*(L*T)) (horizonPicard T f W) :=
    ⟨hT, horizonPicard_lipschitz T f W L hf⟩
  have h := hc.dist_fixedPoint_fixedPoint_of_dist_le' (horizonPicard T f V) hY hZ
    (fun Q => horizonPicard_driving_dist T f W V Q)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
