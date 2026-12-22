module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.RestartedSection
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.CoherentPrefixes

set_option autoImplicit false
open Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
noncomputable section

private theorem finite_reflected_fixed_unique (T h : ℝ≥0) (hpos : 0<h)
    (D : C(ℝ≥0,ℝ)) (hD : -1≤D 0) (f : C(ℝ,ℝ)) (L : ℝ≥0)
    (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (Y Z : C(Icc 0 T,ℝ))
    (hY : horizonPicard T f (driverRestriction T D) Y=Y)
    (hZ : horizonPicard T f (driverRestriction T D) Z=Z) : Y=Z := by
  have hdriver : -1≤driverRestriction T D ⟨0,by simp⟩ := by
    change -1≤D 0
    exact hD
  have hy0 := horizonPicard_fixed_initial T f (driverRestriction T D) Y hY hdriver
  have hz0 := horizonPicard_fixed_initial T f (driverRestriction T D) Z hZ hdriver
  have hzero : Y ⟨0,by simp⟩=Z ⟨0,by simp⟩ := hy0.trans hz0.symm
  have hp : ∀ n : ℕ, ∀ q : Icc 0 T, q.val≤prefixTime h n → Y q=Z q := by
    intro n
    induction n with
    | zero =>
      intro q hq
      have hq0 : q.val=0 := le_antisymm hq zero_le
      have heq : q=⟨0,by simp⟩ := Subtype.ext hq0
      rw [heq]
      exact hzero
    | succ n ih =>
      intro q hq
      let s := prefixTime h n
      change q.val≤s+h at hq
      by_cases hqs : q.val≤s
      · exact ih q hqs
      · have hs : s≤q.val := (lt_of_not_ge hqs).le
        have hsT : s≤T := hs.trans q.property.2
        let u := min h (T-s)
        have hu : u≤h := min_le_left _ _
        have hsu : s+u≤T := by
          calc
            s+u≤s+(T-s) := add_le_add le_rfl (min_le_right _ _)
            _ = T := add_tsub_cancel_of_le hsT
        have hsmall : 2*(L*u)<1 :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu zero_le) zero_le).trans_lt hh
        have hvalue : Y ⟨s,zero_le,hsT⟩=Z ⟨s,zero_le,hsT⟩ := ih ⟨s,zero_le,hsT⟩ le_rfl
        have hys := sectionPath_fixed s u T hsu D f Y hY
        have hzs := sectionPath_fixed s u T hsu D f Z hZ
        rw [hvalue] at hys
        have ha := (horizonSolution_characterization u f L hf hsmall
          (stepDriver u s (Z ⟨s,zero_le,hsT⟩) D)).2 (sectionPath s u T hsu Y)
        have hb := (horizonSolution_characterization u f L hf hsmall
          (stepDriver u s (Z ⟨s,zero_le,hsT⟩) D)).2 (sectionPath s u T hsu Z)
        have heq : sectionPath s u T hsu Y=sectionPath s u T hsu Z :=
          (ha.mp hys).trans (hb.mp hzs).symm
        let r := q.val-s
        have hrh : r≤h := (tsub_le_iff_right).mpr (by simpa only [add_comm] using hq)
        have hrT : r≤T-s := tsub_le_tsub_right q.property.2 s
        have hru : r≤u := le_min hrh hrT
        have he : s+r=q.val := add_tsub_cancel_of_le hs
        have H := congrArg (fun P : C(Icc 0 u,ℝ) => P ⟨r,zero_le,hru⟩) heq
        change Y ⟨s+r,zero_le,(show s+r≤s+u from add_le_add le_rfl hru).trans hsu⟩=
          Z ⟨s+r,zero_le,(show s+r≤s+u from add_le_add le_rfl hru).trans hsu⟩ at H
        simpa only [he] using H
  obtain ⟨n,hn⟩ := exists_nat_gt (T/h)
  have hTn : T≤prefixTime h n := by
    rw [prefixTime_eq_mul]
    exact ((div_lt_iff₀ hpos).mp hn).le
  ext q
  exact hp n q (q.property.2.trans hTn)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
