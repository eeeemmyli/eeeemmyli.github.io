module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericFirstZeroHit
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.CommonClockContact
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GenericCells
noncomputable section

                                                                        
                                                                             
                                                                            
private def sourceUpperTranslatedPath (X : ContinuousPath) (m : ℕ) : ContinuousPath :=
  ⟨fun t => X t-((m:ℝ)+1),X.continuous.sub continuous_const⟩
private def sourceUpperHit (X : ContinuousPath) (m : ℕ) : ℝ≥0∞ :=
  firstZeroHit (sourceUpperTranslatedPath X m)
private def sourceUpperCommonClock (X Y : ContinuousPath) (m : ℕ) : ℝ≥0∞ :=
  min (sourceUpperHit X m) (sourceUpperHit Y m)

private theorem source_upper_hit_isStoppingTime
    {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : Ω → ContinuousPath) (hXN : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)) (m : ℕ) :
    IsStoppingTime F (fun ω => sourceUpperHit (X ω) m) :=
  generic_firstZeroHit_isStoppingTime F (fun ω => sourceUpperTranslatedPath (X ω) m)
    (fun t => (hXN t).sub_const _)

private theorem source_upper_before_hit_le
    (X : ContinuousPath) (m : ℕ) (hInitial : X 0≤(m:ℝ)+1)
    (t : ℝ≥0) (ht : (t:ℝ≥0∞)≤sourceUpperHit X m) : X t≤(m:ℝ)+1 := by
  by_contra hn
  have hXt : (m:ℝ)+1<X t := lt_of_not_ge hn
  obtain ⟨r,hr,hXr⟩ := (intermediate_value_Icc (show (0:ℝ≥0)≤t from zero_le)
    X.continuous.continuousOn) ⟨hInitial,hXt.le⟩
  have hrt : r<t := lt_of_le_of_ne hr.2 (by intro he;subst r;linarith [hXr])
  have hZero : sourceUpperTranslatedPath X m r=0 := sub_eq_zero.mpr hXr
  have hHit : sourceUpperHit X m≤(r:ℝ≥0∞) :=
    (generic_firstZeroHit_le_iff (sourceUpperTranslatedPath X m) r).2 ⟨r,le_rfl,hZero⟩
  have htr : t≤r := by exact_mod_cast ht.trans hHit
  exact (not_lt_of_ge htr) hrt

private theorem unstopped_source_upper_clock_geometry
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I Y S J : Ω → ContinuousPath)
    (hX : IsUnstoppedSourceSolution p v μ F W X R I)
    (hY : IsUnstoppedSourceSolution p v μ F W Y S J) (m : ℕ) :
    IsStoppingTime F (fun ω => sourceUpperCommonClock (X ω) (Y ω) m) ∧
    (∀ᵐ ω : Ω ∂μ,∀ T : ℝ≥0,
      let q := boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) T;
      X ω q∈Icc (-1:ℝ) ((m:ℝ)+1) ∧ Y ω q∈Icc (-1:ℝ) ((m:ℝ)+1)) := by
  refine ⟨(source_upper_hit_isStoppingTime F X hX.adaptedX m).min
    (source_upper_hit_isStoppingTime F Y hY.adaptedX m),?_⟩
  filter_upwards [hX.initial,hY.initial,hX.lowerBarrier,hY.lowerBarrier] with ω hx0 hy0 hx hy
  intro T
  dsimp only
  let q := boundedClock (sourceUpperCommonClock (X ω) (Y ω) m) T
  have hq : (q:ℝ≥0∞)≤sourceUpperCommonClock (X ω) (Y ω) m := by
    change (boundedStopClock (sourceUpperCommonClock (X ω) (Y ω) m) T:ℝ≥0∞)≤_
    rw [boundedStopClock_coe]
    exact min_le_right _ _
  have hX0 : X ω 0≤(m:ℝ)+1 := by rw [hx0];linarith [v.property.2,Nat.cast_nonneg (α := ℝ) m]
  have hY0 : Y ω 0≤(m:ℝ)+1 := by rw [hy0];linarith [v.property.2,Nat.cast_nonneg (α := ℝ) m]
  exact ⟨⟨hx q,source_upper_before_hit_le (X ω) m hX0 q (hq.trans (min_le_left _ _))⟩,
    ⟨hy q,source_upper_before_hit_le (Y ω) m hY0 q (hq.trans (min_le_right _ _))⟩⟩

private theorem source_upper_hit_after_of_profile_bound
    (X : ContinuousPath) (m : ℕ) (T : ℝ≥0)
    (hBound : ∀ r : ℝ≥0,r≤T → X r<(m:ℝ)+1) :
    (T:ℝ≥0∞)<sourceUpperHit X m := by
  apply lt_of_not_ge
  intro hHit
  obtain ⟨r,hr,hZero⟩ := (generic_firstZeroHit_le_iff (sourceUpperTranslatedPath X m) T).1 hHit
  have h := hBound r hr
  change X r-((m:ℝ)+1)=0 at hZero
  linarith

private theorem source_upper_common_clocks_eventually_after
    (X Y : ContinuousPath) (T : ℝ≥0) :
    ∀ᶠ m : ℕ in atTop,(T:ℝ≥0∞)<sourceUpperCommonClock X Y m := by
  let MX := compactMaximum T (driverRestriction T X)
  let MY := compactMaximum T (driverRestriction T Y)
  have hx (r : ℝ≥0) (hr : r≤T) : X r≤MX :=
    le_csSup (compactMaximum_bdd T (driverRestriction T X)) ⟨⟨r,zero_le,hr⟩,rfl⟩
  have hy (r : ℝ≥0) (hr : r≤T) : Y r≤MY :=
    le_csSup (compactMaximum_bdd T (driverRestriction T Y)) ⟨⟨r,zero_le,hr⟩,rfl⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (max MX MY)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hNm : (N:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  apply lt_min
  · apply source_upper_hit_after_of_profile_bound X m T
    intro r hr
    linarith [hx r hr,le_max_left MX MY]
  · apply source_upper_hit_after_of_profile_bound Y m T
    intro r hr
    linarith [hy r hr,le_max_right MX MY]

private theorem original_paths_eq_of_all_upper_clock_eq
    (X Y : ContinuousPath)
    (hEq : ∀ (m : ℕ) (t : ℝ≥0),X (boundedClock (sourceUpperCommonClock X Y m) t)=
      Y (boundedClock (sourceUpperCommonClock X Y m) t)) : X=Y := by
  ext t
  obtain ⟨m,hm⟩ := (source_upper_common_clocks_eventually_after X Y t).exists
  have hClock : boundedClock (sourceUpperCommonClock X Y m) t=t :=
    boundedStopClock_before (sourceUpperCommonClock X Y m) t hm.le
  simpa only [hClock] using hEq m t

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
