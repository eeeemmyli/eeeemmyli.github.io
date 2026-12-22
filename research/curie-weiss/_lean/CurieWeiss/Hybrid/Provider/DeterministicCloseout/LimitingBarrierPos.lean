module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.LimitingBarrierPos
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
private theorem sub_tanh_strict (u : ℝ) (hu : 0<u) : 0<u-Real.tanh u := by
  rw [CurieWeiss.sub_tanh_eq_integral]
  apply intervalIntegral.integral_pos hu (CurieWeiss.continuous_tanh_exact.pow 2).continuousOn
  · intro x hx
    exact sq_nonneg _
  · refine ⟨u/2,⟨by linarith only [hu],by linarith only [hu]⟩,?_⟩
    apply sq_pos_of_pos
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith only [hu])) (Real.cosh_pos _)


public theorem result :
  ∀ δ s : ℝ, 0 < δ → δ ≤ 1 / 100 → s ∈ Ioo (0 : ℝ) 1 →
  Real.artanh s = (1 + δ) * s →
    0 < CurieWeiss.limitingBarrierDifference (1 + δ) s := by
  intro δ s hδ hδ0 hs hroot
  have hsub : Icc (0:ℝ) s⊆Ioo (-1:ℝ) 1 :=
    fun x hx => ⟨by linarith only [hx.1],hx.2.trans_lt hs.2⟩
  have hf := (CurieWeiss.continuousOn_thermodynamicSlope (1+δ)).mono hsub
  have hc : ContinuousOn (CurieWeiss.limitingBarrierIntegrand (1+δ)) (Icc (0:ℝ) s) :=
    hf.neg.sub (CurieWeiss.continuous_tanh_exact.comp_continuousOn hf.neg)
  unfold CurieWeiss.limitingBarrierDifference
  apply intervalIntegral.integral_pos hs.1 hc
  · intro x hx
    have hh := CurieWeiss.thermodynamicSlope_nonpos_below_root δ s x hs hroot ⟨hx.1.le,hx.2⟩
    exact CurieWeiss.sub_tanh_nonneg _ (neg_nonneg.mpr hh)
  · refine ⟨s/2,⟨by linarith only [hs.1],by linarith only [hs.1]⟩,?_⟩
    have hx : s/2∈Ioo (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hs.1,hs.2]⟩
    have hh := CurieWeiss.artanh_ratio_strictMono hx hs (by linarith only [hs.1])
    change Real.artanh (s/2)/(s/2)<Real.artanh s/s at hh
    rw [hroot,mul_div_cancel_right₀ _ hs.1.ne'] at hh
    have hh' := (div_lt_iff₀ hx.1).mp hh
    have hn : 0 < -CurieWeiss.thermodynamicSlope (1+δ) (s/2) := by
      unfold CurieWeiss.thermodynamicSlope
      linarith only [hh']
    exact sub_tanh_strict _ hn
-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.LimitingBarrierPos
