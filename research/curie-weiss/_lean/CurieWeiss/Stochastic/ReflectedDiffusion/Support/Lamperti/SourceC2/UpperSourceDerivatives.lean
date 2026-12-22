module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ActualUpperInverseC2
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.Lamperti.SourceC2.ExactCoefficients

/-! Exact derivatives of the actual mixed inverse on the entire reflected
half-line, INCLUDING the upper join. No lower projected C2 claim is made. -/
set_option autoImplicit false
open Set CurieWeiss.Physical Filter
open scoped Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
noncomputable section

private def upperSourceInverse (p : Parameters) (a b : ℝ) (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ))) : ℝ → ℝ :=
  upperAffineSplice (cappedRawInverse p a b ha hb hnoise) (lampertiChart p 0) 0
    (Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ)))

private theorem upperSourceInverse_derivative_pieces (p : Parameters) (a b : ℝ)
    (ha : a < -1) (hb : 0 < b)
    (hnoise : ∀ y∈Icc a b,0<Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) y/(p.N:ℝ)))
    (z : ℝ) (hz : -1≤z) :
    HasDerivAt (upperSourceInverse p a b ha hb hnoise)
      (if z≤lampertiChart p 0 then deriv (cappedRawInverse p a b ha hb hnoise) z
        else Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))) z ∧
    HasDerivAt (deriv (upperSourceInverse p a b ha hb hnoise))
      (if z≤lampertiChart p 0 then deriv (deriv (cappedRawInverse p a b ha hb hnoise)) z else 0) z := by
  classical
  let f := cappedRawInverse p a b ha hb hnoise
  let c := lampertiChart p 0
  let σ := Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) 0/(p.N:ℝ))
  let l := rawClosedChart p a b ha hb hnoise ⟨a,⟨le_rfl,by linarith⟩⟩
  let r := rawClosedChart p a b ha hb hnoise ⟨b,⟨by linarith,le_rfl⟩⟩
  have hends : l < -1 ∧ c<r := raw_endpoints_straddle_physical_image p a b ha hb hnoise
  have hlc : l<c := hends.1.trans (paper_transformed_target_above_lower p)
  have hF : ContDiffOn ℝ 2 f (Ioo l r) := cappedRawInverse_contDiffOn_two p a b ha hb hnoise
  have hAt (x : ℝ) (hx : x∈Ioo l r) : ContDiffAt ℝ 2 f x :=
    hF.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hDiff (x : ℝ) (hx : x∈Ioo l r) : DifferentiableAt ℝ f x :=
    (hAt x hx).differentiableAt (by norm_num)
  have hDiffD (x : ℝ) (hx : x∈Ioo l r) : DifferentiableAt ℝ (deriv f) x := by
    have H : ContDiffAt ℝ 1 (deriv f) x := (hAt x hx).derivWithin (by norm_num)
    exact H.differentiableAt (by norm_num)
  obtain ⟨h0,h1,h2⟩ := cappedRawInverse_upper_jets p a b ha hb hnoise
  let D : ℝ → ℝ := fun x => if x≤c then deriv f x else σ
  let E : ℝ → ℝ := fun x => if x≤c then deriv (deriv f) x else 0
  have hG (x : ℝ) (hx : l<x) : HasDerivAt (upperSourceInverse p a b ha hb hnoise) (D x) x :=
    upperAffineSplice_hasDerivAt f l r c 0 σ hlc hends.2 hDiff h0 h1.deriv x hx
  have hD (x : ℝ) (hx : l<x) : HasDerivAt D (E x) x := by
    have H := upperAffineSplice_hasDerivAt (deriv f) l r c σ 0 hlc hends.2 hDiffD
      h1.deriv h2.deriv x hx
    have he : upperAffineSplice (deriv f) c σ 0=D := by
      funext y
      simp [D,upperAffineSplice]
    rw [he] at H
    exact H
  have hlz : l<z := hends.1.trans_le hz
  refine ⟨hG z hlz,?_⟩
  apply (hD z hlz).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hlz] with y hy
  exact (hG y hy).deriv

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.Lamperti
