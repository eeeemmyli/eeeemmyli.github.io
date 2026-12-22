module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.IntegratedPhase
import all CurieWeiss.Hybrid.ScalarCrossover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all CurieWeiss.Hybrid.DeterministicCloseoutSupport

open MeasureTheory Set Filter
open scoped Topology

namespace CurieWeiss.Hybrid.Provider.DeterministicCloseout.QuarticPathExample
noncomputable section
@[expose] public section
open CurieWeiss.Physical

-- IMPLEMENTATION_BODY_BEGIN
private theorem quartic_identities (n : ℝ) (hn : 0<n) :
    n*(Real.rpow n (-(1/4:ℝ)))^2=Real.rpow n (1/2:ℝ) ∧
    n*(Real.rpow n (-(1/4:ℝ)))^4=1 ∧
    n*(Real.rpow n (-(1/4:ℝ)))^5=Real.rpow n (-(1/4:ℝ)) := by
  simp only [Real.rpow_eq_pow]
  have h2 : n*(n^(-(1/4:ℝ)))^2=n^(1/2:ℝ) := by
    calc
      _ = n^(1:ℝ) * n^((-(1/4:ℝ))*(2:ℕ)) := by
        rw [Real.rpow_one,Real.rpow_mul_natCast hn.le]
      _ = n^(1+(-(1/4:ℝ))*2) := (Real.rpow_add hn _ _).symm
      _ = _ := by norm_num
  have h4 : n*(n^(-(1/4:ℝ)))^4=1 := by
    calc
      _ = n^(1:ℝ) * n^((-(1/4:ℝ))*(4:ℕ)) := by
        rw [Real.rpow_one,Real.rpow_mul_natCast hn.le]
      _ = n^(1+(-(1/4:ℝ))*4) := (Real.rpow_add hn _ _).symm
      _ = _ := by norm_num
  refine ⟨h2,h4,?_⟩
  calc
    _ = (n*(n^(-(1/4:ℝ)))^4)*n^(-(1/4:ℝ)) := by ring
    _ = _ := by rw [h4,one_mul]

private theorem quartic_delta_le (n : ℕ) (hn : 100000000≤n) :
    Real.rpow (n:ℝ) (-(1/4:ℝ))≤1/100 := by
  have hnR : (100000000:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<100000000) hnR
    (by norm_num : -(1/4:ℝ)≤0)
  have he : Real.rpow (100000000:ℝ) (-(1/4:ℝ))=1/100 := by
    simp only [Real.rpow_eq_pow]
    have hid : (100000000:ℝ)=(100:ℝ)^(4:ℝ) := by norm_num
    rw [hid,←Real.rpow_mul (by norm_num : (0:ℝ)≤100)]
    norm_num [Real.rpow_neg_one]
  simp only [Real.rpow_eq_pow] at he ⊢
  exact h.trans (le_of_eq he)

public theorem result :
  (∃ p : ℕ → Parameters,
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop ∧
    ∀ n, (p n).delta = Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) ∧
  ∀ (p : ℕ → Parameters) (i : ∀ n, Initial (p n)),
    Tendsto (fun n => ((p n).N:ℝ)) atTop atTop →
    (∀ n, (p n).delta = Real.rpow ((p n).N:ℝ) (-(1/4:ℝ))) →
    (∀ᶠ n in atTop, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      CurieWeiss.effectiveTanh (p n).N (beta (p n)) r = r) ∧
    ∀ r : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < r n ∧ r n < 1 ∧
        CurieWeiss.effectiveTanh (p n).N (beta (p n)) (r n) = r n) →
      Tendsto (fun n =>
        (CurieWeiss.exactPotential (p n).N (beta (p n)) (r n)-wellF (p n)) /
          (p n).delta^5) atTop (𝓝 (63/40:ℝ)) ∧
      Tendsto (fun n => GJ (p n) (i n)/GD (p n) (i n)) atTop (𝓝 (1:ℝ)) := by
  constructor
  · let nn : ℕ→ℕ := fun n => 2*100000000*(n+1)
    have hbig (n : ℕ) : 100000000≤nn n := by dsimp only [nn]; omega
    have hnpos (n : ℕ) : 0<nn n := lt_of_lt_of_le (by norm_num) (hbig n)
    let pp : ℕ→Parameters := fun n =>
      { N := nn n
        delta := Real.rpow (nn n:ℝ) (-(1/4:ℝ))
        N_pos := hnpos n
        N_even := ⟨100000000*(n+1),by dsimp only [nn]; ring⟩
        delta_pos := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hnpos n)) _
        delta_le := quartic_delta_le (nn n) (hbig n) }
    refine ⟨pp,?_,fun n => rfl⟩
    have hn : Tendsto (fun n:ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have ht := hn.const_mul_atTop (by norm_num : (0:ℝ)<200000000)
    convert ht using 1
    funext n
    simp only [pp,nn,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · intro p i hN hpath
    have hd : Tendsto (fun n => (p n).delta) atTop (𝓝 (0:ℝ)) := by
      have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp hN
      exact hh.congr' (Filter.Eventually.of_forall (fun n => (hpath n).symm))
    have hKvalue (n : ℕ) : K (p n)=Real.rpow ((p n).N:ℝ) (1/2:ℝ) := by
      dsimp only [K]
      rw [hpath n]
      exact (quartic_identities _ (Nat.cast_pos.mpr (p n).N_pos)).1
    have hMvalue (n : ℕ) : ((p n).N:ℝ)*(p n).delta^4=1 := by
      rw [hpath n]
      exact (quartic_identities _ (Nat.cast_pos.mpr (p n).N_pos)).2.1
    have hLvalue (n : ℕ) : L (p n)=(p n).delta := by
      dsimp only [L]
      rw [hpath n]
      exact (quartic_identities _ (Nat.cast_pos.mpr (p n).N_pos)).2.2
    have hk : Tendsto (fun n => K (p n)) atTop atTop := by
      have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
      exact hh.congr' (Filter.Eventually.of_forall (fun n => (hKvalue n).symm))
    have hm : Tendsto (fun n => ((p n).N:ℝ)*(p n).delta^4) atTop (𝓝 (1:ℝ)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (1:ℝ))).congr'
        (Filter.Eventually.of_forall (fun n => (hMvalue n).symm))
    have hl : Tendsto (fun n => L (p n)) atTop (𝓝 (0:ℝ)) :=
      hd.congr' (Filter.Eventually.of_forall (fun n => (hLvalue n).symm))
    have hp := CurieWeiss.Hybrid.physical_actual_root_M_regimes p hd hk
    refine ⟨hp.1,?_⟩
    intro r hr
    have hb := ((hp.2 r hr).2.1) 1 (by norm_num) hm
    obtain ⟨C,K0,hC,hK0,hbound,hcases⟩ := CurieWeiss.Hybrid.hybrid_coarse_green_q25
    have hg := ((hcases p i hd hk).1 hl).2
    refine ⟨?_,hg⟩
    convert hb using 1 <;> norm_num

-- IMPLEMENTATION_BODY_END

end
end
end CurieWeiss.Hybrid.Provider.DeterministicCloseout.QuarticPathExample
