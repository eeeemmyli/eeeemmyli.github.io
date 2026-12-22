module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericProjectedCoefficients
set_option autoImplicit false
open Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                          
                                                                               
private theorem generic_source_extended_energy_bound (p : Parameters) :
    ∃ Lb Ls : ℝ≥0,
      (∀ x y : ℝ,|extendedDrift p x-extendedDrift p y|≤(Lb:ℝ)*|x-y|) ∧
      (∀ x y : ℝ,|extendedSigma p x-extendedSigma p y|≤(Ls:ℝ)*|x-y|) ∧
      ∀ x y : ℝ,2*(x-y)*(extendedDrift p x-extendedDrift p y)+
        (extendedSigma p x-extendedSigma p y)^2≤
        (2*(Lb:ℝ)+(Ls:ℝ)^2)*(x-y)^2 := by
  obtain ⟨Lb,hLb⟩ := generic_source_drift_global_lipschitz p
  obtain ⟨Ls,hLs⟩ := generic_source_sigma_global_lipschitz p
  have hb (x y : ℝ) : |extendedDrift p x-extendedDrift p y|≤(Lb:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hLb.dist_le_mul x y
  have hs (x y : ℝ) : |extendedSigma p x-extendedSigma p y|≤(Ls:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hLs.dist_le_mul x y
  refine ⟨Lb,Ls,hb,hs,fun x y => ?_⟩
  have hprod : (x-y)*(extendedDrift p x-extendedDrift p y)≤(Lb:ℝ)*(x-y)^2 := by
    calc
      _ ≤ |(x-y)*(extendedDrift p x-extendedDrift p y)| := le_abs_self _
      _ = |x-y| *|extendedDrift p x-extendedDrift p y| := abs_mul _ _
      _ ≤ |x-y| *((Lb:ℝ)*|x-y|) := mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg _)
      _ = (Lb:ℝ)*|x-y|^2 := by ring
      _ = (Lb:ℝ)*(x-y)^2 := by rw [sq_abs]
  have hsquare : (extendedSigma p x-extendedSigma p y)^2≤(Ls:ℝ)^2*(x-y)^2 := by
    have h := mul_self_le_mul_self (abs_nonneg (extendedSigma p x-extendedSigma p y)) (hs x y)
    simpa only [←pow_two,mul_pow,sq_abs] using h
  nlinarith

private theorem generic_source_physical_exact_energy_bound (p : Parameters) :
    ∃ K : ℝ,0≤K ∧ ∀ x∈Icc (-1:ℝ) 0,∀ y∈Icc (-1:ℝ) 0,
      2*(x-y)*(CurieWeiss.exactDrift p.N (beta p) x-CurieWeiss.exactDrift p.N (beta p) y)+
        (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) x/(p.N:ℝ))-
          Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))^2≤K*(x-y)^2 := by
  obtain ⟨Lb,Ls,hb,hs,hEnergy⟩ := generic_source_extended_energy_bound p
  refine ⟨2*(Lb:ℝ)+(Ls:ℝ)^2,by positivity,fun x hx y hy => ?_⟩
  have h := hEnergy x y
  simpa only [extendedDrift,extendedSigma,generic_physical_projection_agrees x hx,
    generic_physical_projection_agrees y hy] using h

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
