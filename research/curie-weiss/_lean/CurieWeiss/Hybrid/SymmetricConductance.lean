module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CurieWeiss.Hybrid
noncomputable section
@[expose] public section

-- IMPLEMENTATION_BODY_BEGIN
private theorem symmetric_conductance_raw (N k : ℕ) (β : ℝ) (hk : k < N) :
    CurieWeiss.edgeConductance N k β =
      Real.sqrt (CurieWeiss.stateWeight N k β * CurieWeiss.stateWeight N (k+1) β) *
        Real.sqrt (CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β) := by
  have hw0 := CurieWeiss.stateWeight_pos N k β hk.le
  have hw1 := CurieWeiss.stateWeight_pos N (k+1) β (by omega)
  have hl := CurieWeiss.upwardRate_pos N k β hk
  have hm := CurieWeiss.downwardRate_pos N (k+1) β (by omega)
  have hc := CurieWeiss.edgeConductance_pos N k β hk
  have hb := CurieWeiss.detailed_balance N k β hk
  have hs :
      (Real.sqrt (CurieWeiss.stateWeight N k β * CurieWeiss.stateWeight N (k+1) β) *
        Real.sqrt (CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β))^2 =
      CurieWeiss.edgeConductance N k β ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (mul_pos hw0 hw1).le,Real.sq_sqrt (mul_pos hl hm).le]
    calc
      _ = (CurieWeiss.upwardRate N k β * CurieWeiss.stateWeight N k β) *
          (CurieWeiss.downwardRate N (k+1) β * CurieWeiss.stateWeight N (k+1) β) := by ring
      _ = (CurieWeiss.upwardRate N k β * CurieWeiss.stateWeight N k β)^2 := by
        rw [← hb]
        ring
      _ = _ := rfl
  have hroot : 0 ≤
      Real.sqrt (CurieWeiss.stateWeight N k β * CurieWeiss.stateWeight N (k+1) β) *
        Real.sqrt (CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith only [hs,hroot,hc]

private theorem edge_rate_geometric_mean_raw (N k : ℕ) (β : ℝ) (hk : k < N) :
    Real.sqrt (CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β) =
      (N:ℝ) * Real.sqrt ((1-CurieWeiss.magnetization N k) *
        (1+CurieWeiss.magnetization N (k+1))) /
          (4*Real.cosh (β*CurieWeiss.edgeMidpoint N k)) := by
  have hN : 0 < N := by omega
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hnne : (N:ℝ) ≠ 0 := hn.ne'
  let u := CurieWeiss.magnetization N k
  let v := CurieWeiss.magnetization N (k+1)
  let y := CurieWeiss.edgeMidpoint N k
  let H := Real.cosh (β*y)
  have hH : 0 < H := Real.cosh_pos _
  have hnk : (k:ℝ) < (N:ℝ) := Nat.cast_lt.mpr hk
  have huEq : 1-u = 2*((N:ℝ)-(k:ℝ))/(N:ℝ) := by
    dsimp only [u,CurieWeiss.magnetization]
    field_simp [hnne]
    ring
  have hvEq : 1+v = 2*((k:ℝ)+1)/(N:ℝ) := by
    dsimp only [v,CurieWeiss.magnetization]
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have hu : 0 < 1-u := by
    rw [huEq]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hnk)) hn
  have hv : 0 < 1+v := by
    rw [hvEq]
    positivity
  have hP : 0 ≤ (1-u)*(1+v) := (mul_pos hu hv).le
  have hfield : CurieWeiss.magnetization N (k+1)-1/(N:ℝ) = y := by
    dsimp only [y,CurieWeiss.edgeMidpoint,CurieWeiss.magnetization]
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have hup : CurieWeiss.upwardRate N k β =
      (N:ℝ)*(1-u)/4*(1+Real.tanh (β*y)) := by
    unfold CurieWeiss.upwardRate
    change ((N:ℝ)-(k:ℝ))/2*(1+Real.tanh (β*y)) = _
    rw [huEq]
    field_simp [hnne]
    ring
  have hdown : CurieWeiss.downwardRate N (k+1) β =
      (N:ℝ)*(1+v)/4*(1-Real.tanh (β*y)) := by
    unfold CurieWeiss.downwardRate
    rw [hfield,Nat.cast_add,Nat.cast_one,hvEq]
    field_simp [hnne]
    ring
  have htprod : (1+Real.tanh (β*y))*(1-Real.tanh (β*y)) = 1/H^2 := by
    have hp := CurieWeiss.one_add_tanh_eq_exp_div_cosh (β*y)
    have hm : 1-Real.tanh (β*y) = Real.exp (-(β*y))/H := by
      simpa only [Real.tanh_neg,Real.cosh_neg,sub_eq_add_neg] using
        CurieWeiss.one_add_tanh_eq_exp_div_cosh (-(β*y))
    rw [hp,hm,div_mul_div_comm,← Real.exp_add]
    simp only [add_neg_cancel,Real.exp_zero,pow_two,H]
  have hprod : CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β =
      (N:ℝ)^2*((1-u)*(1+v))/(16*H^2) := by
    rw [hup,hdown]
    calc
      _ = ((N:ℝ)^2*((1-u)*(1+v))/16) *
          ((1+Real.tanh (β*y))*(1-Real.tanh (β*y))) := by ring
      _ = _ := by rw [htprod]; ring
  have hrhs : ((N:ℝ)*Real.sqrt ((1-u)*(1+v))/(4*H))^2 =
      CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β := by
    rw [hprod,div_pow,mul_pow,mul_pow,Real.sq_sqrt hP]
    norm_num
  have hleft : 0 ≤ Real.sqrt
      (CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β) :=
    Real.sqrt_nonneg _
  have hright : 0 ≤ (N:ℝ)*Real.sqrt ((1-u)*(1+v))/(4*H) := by positivity
  have hsq := Real.sq_sqrt
    (mul_pos (CurieWeiss.upwardRate_pos N k β hk)
      (CurieWeiss.downwardRate_pos N (k+1) β (by omega))).le
  change Real.sqrt (CurieWeiss.upwardRate N k β * CurieWeiss.downwardRate N (k+1) β) =
    (N:ℝ)*Real.sqrt ((1-u)*(1+v))/(4*H)
  nlinarith only [hsq,hrhs,hleft,hright]

public theorem edge_conductance_symmetric (p : CurieWeiss.Physical.Parameters)
    (k : CurieWeiss.Physical.Edge p) :
    CurieWeiss.edgeConductance p.N k.val (CurieWeiss.Physical.beta p) =
      Real.sqrt (CurieWeiss.stateWeight p.N k.val (CurieWeiss.Physical.beta p) *
        CurieWeiss.stateWeight p.N (k.val+1) (CurieWeiss.Physical.beta p)) *
      Real.sqrt (CurieWeiss.upwardRate p.N k.val (CurieWeiss.Physical.beta p) *
        CurieWeiss.downwardRate p.N (k.val+1) (CurieWeiss.Physical.beta p)) :=
  CurieWeiss.Hybrid.symmetric_conductance_raw p.N k.val (CurieWeiss.Physical.beta p) k.isLt

public theorem edge_rate_product_sqrt (p : CurieWeiss.Physical.Parameters)
    (k : CurieWeiss.Physical.Edge p) :
    Real.sqrt (CurieWeiss.upwardRate p.N k.val (CurieWeiss.Physical.beta p) *
      CurieWeiss.downwardRate p.N (k.val+1) (CurieWeiss.Physical.beta p)) =
        (p.N:ℝ)*Real.sqrt ((1-CurieWeiss.magnetization p.N k.val)*
          (1+CurieWeiss.magnetization p.N (k.val+1))) /
            (4*Real.cosh (CurieWeiss.Physical.beta p*CurieWeiss.edgeMidpoint p.N k.val)) :=
  CurieWeiss.Hybrid.edge_rate_geometric_mean_raw p.N k.val (CurieWeiss.Physical.beta p) k.isLt

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid
