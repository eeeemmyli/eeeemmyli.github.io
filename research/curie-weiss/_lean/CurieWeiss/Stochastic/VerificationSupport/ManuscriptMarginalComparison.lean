module

import all CurieWeiss.Hybrid.Provider.JointGreenComparison

/-! Private source-exact assembly for CW_comparison_proof.tex:267–275.
The stronger resistance rate is obtained from the two common-reference
errors, not by absorbing the exponentially small tail into 1/N.
This supplemental module does not change any certified Hybrid declaration. -/
set_option autoImplicit false
open MeasureTheory Set CurieWeiss.Physical
open CurieWeiss.Hybrid.Provider.JointGreenComparison
namespace CurieWeiss.Stochastic.VerificationSupport.ManuscriptMarginalComparison
noncomputable section

private theorem source_sharp_resistance_relative :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        |RJ p i / RD p i - 1| ≤ C / (p.N : ℝ) := by
  obtain ⟨Cj,Kj,hCj,hKj,hj⟩ := actual_jump_resistance_marginal
  obtain ⟨Cd,Kd,hCd,hKd,hd⟩ := actual_diffusion_resistance_comparison
  obtain ⟨a,Ka,ha,hKa,hl⟩ := actual_four_normalized_marginals_lower
  refine ⟨2*(Cj+Cd)/a,max Ka (max Kj Kd),by positivity,
    hKa.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hpA : Ka ≤ K p := (le_max_left _ _).trans hp
  have hpJ : Kj ≤ K p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpD : Kd ≤ K p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hn : (0:ℝ) < p.N := Nat.cast_pos.mpr p.N_pos
  have hw := w_pos p
  let ref := ∫ x in position p i.val..0,
    Real.cosh (beta p*x)*Real.exp ((p.N:ℝ)*CurieWeiss.entropyPotential (beta p) x)
  have hj' : |RJ p i/(p.N:ℝ)-ref| ≤ (Cj+Cd)*w p*(1/(p.N:ℝ)) := by
    calc
      _ ≤ Cj*w p/(p.N:ℝ) := hj p i hpJ
      _ ≤ (Cj+Cd)*w p*(1/(p.N:ℝ)) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show Cj ≤ Cj+Cd by linarith) hw.le)
          (one_div_pos.mpr hn).le
        simpa only [div_eq_mul_inv, one_mul] using this
  have hd' : |RD p i/(p.N:ℝ)-ref| ≤ (Cj+Cd)*w p*(1/(p.N:ℝ)) := by
    calc
      _ ≤ Cd*w p/(p.N:ℝ) := hd p i hpD
      _ ≤ (Cj+Cd)*w p*(1/(p.N:ℝ)) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show Cd ≤ Cj+Cd by linarith) hw.le)
          (one_div_pos.mpr hn).le
        simpa only [div_eq_mul_inv, one_mul] using this
  have hlow := (hl p i hpA).2.2.2
  have hRpos : 0 < RD p i := by
    have : 0 < RD p i/(p.N:ℝ) := (mul_pos ha hw).trans_le hlow
    exact (div_pos_iff.mp this).resolve_right (by intro h; linarith [h.2]) |>.1
  have hh := relative_pair_from_actual_reference a (w p) (Cj+Cd) (1/(p.N:ℝ))
    (RJ p i/(p.N:ℝ)) (RD p i/(p.N:ℝ)) ref ha hw (by positivity)
    (by positivity) hlow hj' hd'
  have he : (RJ p i/(p.N:ℝ))/(RD p i/(p.N:ℝ))=RJ p i/RD p i := by
    field_simp [hn.ne',hRpos.ne']
  rw [he] at hh
  simpa only [div_eq_mul_inv, one_mul] using hh

private theorem source_four_marginal_upper :
    ∃ C K0 : ℝ, 0 < C ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
        Real.exp ((p.N:ℝ)*wellF p)*WJ p ≤ C*w p ∧
        Real.exp ((p.N:ℝ)*wellU p)*WD p ≤ C*w p ∧
        RJ p i/(p.N:ℝ) ≤ C*w p ∧ RD p i/(p.N:ℝ) ≤ C*w p := by
  obtain ⟨Cj,cj,Kj,hCj,hcj,hKj,hj⟩ := actual_discrete_centered_well_mass_matching
  obtain ⟨Cd,cd,Kd,hCd,hcd,hKd,hd⟩ := actual_diffusion_well_mass_comparison
  obtain ⟨Cr,Kr,hCr,hKr,hr⟩ := actual_jump_resistance_marginal
  obtain ⟨Cs,Ks,hCs,hKs,hs⟩ := actual_diffusion_resistance_comparison
  obtain ⟨B,hB,hb⟩ := actual_reference_pair_integral_upper
  let C := B+2*Cj+2*Cd+Cr+Cs
  refine ⟨C,max Kj (max Kd (max Kr Ks)),by dsimp [C]; positivity,
    hKj.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hpJ : Kj ≤ K p := (le_max_left _ _).trans hp
  have hpD : Kd ≤ K p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpR : Kr ≤ K p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpS : Ks ≤ K p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hK : 1 ≤ K p := hKj.trans hpJ
  have hn : (1:ℝ) ≤ p.N := Nat.one_le_cast.mpr p.N_pos
  have hn0 : (0:ℝ) < p.N := Nat.cast_pos.mpr p.N_pos
  have hw := (w_pos p).le
  have hInv : 1/(p.N:ℝ) ≤ 1 := (div_le_one hn0).mpr hn
  have hExp (c:ℝ) (hc:0<c) : Real.exp (-c*K p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) (by linarith only [hK]))
  have hErr (c:ℝ) (hc:0<c) : 1/(p.N:ℝ)+Real.exp (-c*K p) ≤ 2 := by
    linarith [hExp c hc]
  have hmass (A ref D c:ℝ) (hD:0<D) (hc:0<c)
      (he:|A-ref|≤D*w p*(1/(p.N:ℝ)+Real.exp (-c*K p)))
      (hu:ref≤B*w p) : A ≤ (B+2*D)*w p := by
    have he' := he.trans (mul_le_mul_of_nonneg_left (hErr c hc) (mul_nonneg hD.le hw))
    have hab := le_abs_self (A-ref)
    nlinarith only [he',hab,hu]
  have hres (A ref D:ℝ) (hD:0<D) (he:|A-ref|≤D*w p/(p.N:ℝ))
      (hu:ref≤B*w p) : A ≤ (B+D)*w p := by
    have he' : |A-ref| ≤ D*w p := he.trans (div_le_self (mul_nonneg hD.le hw) hn)
    have hab := le_abs_self (A-ref)
    nlinarith only [he',hab,hu]
  have hbounds := hb p i hK
  have h1 := hmass _ _ Cj cj hCj hcj (hj p hpJ) hbounds.1
  have h2 := hmass _ _ Cd cd hCd hcd (hd p hpD) hbounds.1
  have h3 := hres _ _ Cr hCr (hr p i hpR) hbounds.2
  have h4 := hres _ _ Cs hCs (hs p i hpS) hbounds.2
  have hjC : B+2*Cj ≤ C := by dsimp [C]; linarith
  have hdC : B+2*Cd ≤ C := by dsimp [C]; linarith
  have hrC : B+Cr ≤ C := by dsimp [C]; linarith
  have hsC : B+Cs ≤ C := by dsimp [C]; linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hjC hw),
    h2.trans (mul_le_mul_of_nonneg_right hdC hw),
    h3.trans (mul_le_mul_of_nonneg_right hrC hw),
    h4.trans (mul_le_mul_of_nonneg_right hsC hw)⟩

private theorem actual_source_exact_marginal_comparison :
    ∃ C c a K0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < a ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
      let WJc := Real.exp ((p.N : ℝ) * wellF p) * WJ p
      let WDc := Real.exp ((p.N : ℝ) * wellU p) * WD p
      |WJc / WDc - 1| ≤ C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ∧
      |RJ p i / RD p i - 1| ≤ C / (p.N : ℝ) ∧
      a * w p ≤ WJc ∧ WJc ≤ C * w p ∧
      a * w p ≤ WDc ∧ WDc ≤ C * w p ∧
      a * (p.N : ℝ) * w p ≤ RJ p i ∧ RJ p i ≤ C * (p.N : ℝ) * w p ∧
      a * (p.N : ℝ) * w p ≤ RD p i ∧ RD p i ≤ C * (p.N : ℝ) * w p := by
  obtain ⟨Cm,c,Km,hCm,hc,hKm,hm⟩ := actual_relative_marginal_pair
  obtain ⟨Cr,Kr,hCr,hKr,hr⟩ := source_sharp_resistance_relative
  obtain ⟨Cu,Ku,hCu,hKu,hu⟩ := source_four_marginal_upper
  obtain ⟨a,Ka,ha,hKa,hl⟩ := actual_four_normalized_marginals_lower
  let C := Cm+Cr+Cu
  refine ⟨C,c,a,max Km (max Kr (max Ku Ka)),by dsimp [C]; positivity,hc,ha,
    hKm.trans (le_max_left _ _),?_⟩
  intro p i hp
  have hpM : Km ≤ K p := (le_max_left _ _).trans hp
  have hpR : Kr ≤ K p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpU : Ku ≤ K p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpA : Ka ≤ K p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hn : (0:ℝ) < p.N := Nat.cast_pos.mpr p.N_pos
  have hw := (w_pos p).le
  have hCmC : Cm ≤ C := by dsimp [C]; linarith
  have hCrC : Cr ≤ C := by dsimp [C]; linarith
  have hCuC : Cu ≤ C := by dsimp [C]; linarith
  have hm' := (hm p i hpM).2.2.1
  have hr' := hr p i hpR
  have hu' := hu p i hpU
  have hl' := hl p i hpA
  dsimp only
  refine ⟨hm'.trans (mul_le_mul_of_nonneg_right hCmC (by positivity)),
    hr'.trans (div_le_div_of_nonneg_right hCrC hn.le),hl'.1,
    hu'.1.trans (mul_le_mul_of_nonneg_right hCuC hw),hl'.2.1,
    hu'.2.1.trans (mul_le_mul_of_nonneg_right hCuC hw),?_,?_,?_,?_⟩
  · have hh := (le_div_iff₀ hn).mp hl'.2.2.1
    nlinarith only [hh]
  · have hh := (div_le_iff₀ hn).mp hu'.2.2.1
    have hc' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCuC hw) hn.le
    nlinarith only [hh,hc']
  · have hh := (le_div_iff₀ hn).mp hl'.2.2.2
    nlinarith only [hh]
  · have hh := (div_le_iff₀ hn).mp hu'.2.2.2
    have hc' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCuC hw) hn.le
    nlinarith only [hh,hc']

end
end CurieWeiss.Stochastic.VerificationSupport.ManuscriptMarginalComparison
