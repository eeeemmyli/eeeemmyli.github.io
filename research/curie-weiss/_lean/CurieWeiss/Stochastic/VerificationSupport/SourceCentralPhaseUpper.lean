module

import all CurieWeiss.Hybrid.Provider.ActualProfilePair
import CurieWeiss.Canonical.Pilot.CenteredPhaseComparison
import CurieWeiss.Hybrid.ResidualCalculus

set_option autoImplicit false
open MeasureTheory Set
open CurieWeiss.Physical
open CurieWeiss.Hybrid.Provider.ActualProfilePair
noncomputable section
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch

                                                                  
                                                                                
                                                                               
                                                                               
private theorem actual_source_central_phase_upper
    (p : CurieWeiss.Physical.Parameters) (a b : ℝ)
    (ha : |a| ≤ 3 * Real.sqrt p.delta)
    (hb : |b| ≤ 3 * Real.sqrt p.delta)
    (hzero : CurieWeiss.thermodynamicSlope (CurieWeiss.Physical.beta p) a = 0) :
    |CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) b -
      CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) a| ≤
        12 * p.delta * (b - a) ^ 2 ∧
    |(∫ y in (0 : ℝ)..b, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y) -
      (∫ y in (0 : ℝ)..a, CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y)| ≤
        12 * p.delta * (b - a) ^ 2 := by
  let S := Icc (min a b) (max a b)
  have hseg (y : ℝ) (hy : y ∈ S) :=
    CurieWeiss.Physical.centered_segment_bounds a b y (3 * Real.sqrt p.delta) ha hb hy
  have hmem (y : ℝ) (hy : y ∈ S) : y ∈ Ioo (-1:ℝ) 1 :=
    (central_three_derivative_bounds p y (hseg y hy).1).1
  have hSlope (y : ℝ) (hy : y ∈ S) :
      |CurieWeiss.thermodynamicSlope (beta p) y| ≤
        (12*p.delta)*|b-a| := by
    have h := central_three_lipschitz p a y ha (hseg y hy).1
    rw [hzero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hseg y hy).2
      (mul_nonneg (by norm_num) p.delta_pos.le))
  have hFder (y : ℝ) (hy : y ∈ S) :
      HasDerivWithinAt (CurieWeiss.entropyPotential (beta p))
        (CurieWeiss.thermodynamicSlope (beta p) y) S y :=
    (CurieWeiss.hasDerivAt_entropyPotential (beta p) y (hmem y hy)).hasDerivWithinAt
  have hVder (y : ℝ) (hy : y ∈ S) :
      HasDerivWithinAt (fun z : ℝ => ∫ r in (0:ℝ)..z,CurieWeiss.reducedSlope (beta p) r)
        (CurieWeiss.reducedSlope (beta p) y) S y :=
    (CurieWeiss.Hybrid.hasDerivAt_integral_reducedSlope (beta p) y (hmem y hy)).hasDerivWithinAt
  have hFb (y : ℝ) (hy : y ∈ S) :
      ‖CurieWeiss.thermodynamicSlope (beta p) y‖≤(12*p.delta)*|b-a| := by
    simpa only [Real.norm_eq_abs] using hSlope y hy
  have hVb (y : ℝ) (hy : y ∈ S) :
      ‖CurieWeiss.reducedSlope (beta p) y‖≤(12*p.delta)*|b-a| := by
    rw [Real.norm_eq_abs,CurieWeiss.reducedSlope_eq_tanh (beta p) y (hmem y hy)]
    exact (CurieWeiss.Physical.centered_tanh_abs_bounds _).1.trans (hSlope y hy)
  have hF := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hFder hFb
    (convex_Icc _ _) (left_mem_uIcc : a ∈ S) (right_mem_uIcc : b ∈ S)
  have hV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hVder hVb
    (convex_Icc _ _) (left_mem_uIcc : a ∈ S) (right_mem_uIcc : b ∈ S)
  have hcost : ((12*p.delta)*|b-a|)*|b-a|=12*p.delta*(b-a)^2 := by
    calc
      _ = 12*p.delta*(|b-a| * |b-a|) := by ring
      _ = _ := by rw [←pow_two,sq_abs]
  constructor
  · calc
      _ ≤ ((12*p.delta)*|b-a|)*|b-a| := by simpa only [Real.norm_eq_abs] using hF
      _ = _ := hcost
  · calc
      _ ≤ ((12*p.delta)*|b-a|)*|b-a| := by simpa only [Real.norm_eq_abs] using hV
      _ = _ := hcost

end CurieWeiss.Stochastic.ReflectedDiffusionResearch
end
