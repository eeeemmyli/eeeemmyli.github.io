module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.SkeletonCylinders
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernel
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedPMF
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernelSingleton
import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeTargetState

/-!
Private actual skeleton-law finite-history identities. These are not
assumptions about a restart law. The imported next-cylinder theorem must
pass its own coordinator proof gate before this candidate is accepted.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem skeleton_prefix_last_next (p : Parameters) (start : State p) (n : ℕ)
    (A : Set (∀ _ : Finset.Iic n, State p)) (i j : State p)
    (hA : MeasurableSet A) (hAi : ∀ h ∈ A, h ⟨n, by simp⟩ = i) :
    skeletonLaw p start {y | Preorder.frestrictLe n y ∈ A ∧ y (n+1) = j} =
      skeletonLaw p start {y | Preorder.frestrictLe n y ∈ A} *
        ENNReal.ofReal (embeddedWeight p i j) := by
  have hcyl := skeleton_next_cylinder p start n A ({j} : Set (State p))
    hA (MeasurableSet.singleton j)
  calc
    _ = ∫⁻ h in A, embeddedKernel p (h ⟨n, by simp⟩) {j}
        ∂(skeletonLaw p start).map (Preorder.frestrictLe n) := by
      simpa only [Set.mem_singleton_iff] using hcyl
    _ = ∫⁻ _ in A, ENNReal.ofReal (embeddedWeight p i j)
        ∂(skeletonLaw p start).map (Preorder.frestrictLe n) := by
      apply setLIntegral_congr_fun hA
      intro h hh
      dsimp only
      rw [hAi h hh, embeddedKernel_singleton]
    _ = ENNReal.ofReal (embeddedWeight p i j) *
        ((skeletonLaw p start).map (Preorder.frestrictLe n)) A :=
      setLIntegral_const _ _
    _ = _ := by
      rw [Measure.map_apply (by fun_prop) hA, mul_comm]
      rfl

private def avoidingPrefix (p : Parameters) (n : ℕ) :
    Set (∀ _ : Finset.Iic n, State p) :=
  {h | ∀ k : Finset.Iic n, h k ≠ targetState p}

private theorem avoidingPrefix_measurable (p : Parameters) (n : ℕ) :
    MeasurableSet (avoidingPrefix p n) := by
  unfold avoidingPrefix
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl

private theorem avoidingPrefix_iff (p : Parameters) (n : ℕ) (y : ℕ → State p) :
    Preorder.frestrictLe n y ∈ avoidingPrefix p n ↔
      ∀ k : ℕ, k ≤ n → y k ≠ targetState p := by
  constructor
  · intro h k hk
    exact h ⟨k, by simpa using hk⟩
  · intro h k
    exact h k.val (Finset.mem_Iic.mp k.property)

private theorem avoiding_endpoint_measurable (p : Parameters) (n : ℕ) (i : State p) :
    MeasurableSet {y : ℕ → State p |
      Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i} := by
  exact ((avoidingPrefix_measurable p n).preimage (by fun_prop)).inter
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)

private theorem skeleton_avoiding_endpoint_next (p : Parameters) (start : State p)
    (n : ℕ) (i j : State p) :
    skeletonLaw p start {y |
      (Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i) ∧ y (n+1) = j} =
      skeletonLaw p start {y |
        Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i} *
          ENNReal.ofReal (embeddedWeight p i j) := by
  let A : Set (∀ _ : Finset.Iic n, State p) :=
    {h | h ∈ avoidingPrefix p n ∧ h ⟨n, by simp⟩ = i}
  have hA : MeasurableSet A := by
    change MeasurableSet (avoidingPrefix p n ∩
      {h : ∀ _ : Finset.Iic n, State p | h ⟨n, by simp⟩ = i})
    exact (avoidingPrefix_measurable p n).inter
      (measurableSet_eq_fun (measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n)) measurable_const)
  have hAi : ∀ h ∈ A, h ⟨n, by simp⟩ = i := fun h hh => hh.2
  simpa only [A, Set.mem_setOf_eq, Preorder.frestrictLe_apply] using
    skeleton_prefix_last_next p start n A i j hA hAi

private theorem finite_event_partition {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    (μ : Measure Ω) (A : Set Ω) (f : Ω → E) (hf : Measurable f) :
    μ A = ∑ i : E, μ (A ∩ {x | f x = i}) := by
  classical
  calc
    μ A = (μ.restrict A) Set.univ := by simp
    _ = ∑ i : E, (μ.restrict A) (f ⁻¹' {i}) := by
      symm
      simpa only [Finset.coe_univ, Set.preimage_univ] using
        (sum_measure_preimage_singleton (μ := μ.restrict A) Finset.univ
          (fun i hi => (MeasurableSet.singleton i).preimage hf))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Measure.restrict_apply ((MeasurableSet.singleton i).preimage hf)]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      exact and_comm

private theorem skeleton_avoiding_next_sum (p : Parameters) (start : State p)
    (n : ℕ) (j : State p) :
    skeletonLaw p start {y |
      Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y (n+1) = j} =
      ∑ i : State p,
        skeletonLaw p start {y |
          Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i} *
            ENNReal.ofReal (embeddedWeight p i j) := by
  calc
    _ = ∑ i : State p,
        skeletonLaw p start
          ({y | Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y (n+1) = j} ∩
            {y | y n = i}) :=
      finite_event_partition (skeletonLaw p start) _ (fun y => y n) (measurable_pi_apply n)
    _ = ∑ i : State p,
        skeletonLaw p start {y |
          (Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i) ∧ y (n+1) = j} := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ext y
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      tauto
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact skeleton_avoiding_endpoint_next p start n i j

private theorem avoidingPrefix_succ_iff (p : Parameters) (n : ℕ) (y : ℕ → State p) :
    Preorder.frestrictLe (n+1) y ∈ avoidingPrefix p (n+1) ↔
      Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y (n+1) ≠ targetState p := by
  rw [avoidingPrefix_iff, avoidingPrefix_iff]
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h (n+1) le_rfl⟩
  · intro h k hk
    by_cases hkn : k ≤ n
    · exact h.1 k hkn
    · have he : k = n+1 := by omega
      simpa only [he] using h.2

private theorem skeleton_avoiding_endpoint_recurrence (p : Parameters) (start : State p)
    (n : ℕ) (j : State p) :
    skeletonLaw p start {y |
      Preorder.frestrictLe (n+1) y ∈ avoidingPrefix p (n+1) ∧ y (n+1) = j} =
      if j = targetState p then 0 else
        ∑ i : State p,
          skeletonLaw p start {y |
            Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y n = i} *
              ENNReal.ofReal (embeddedWeight p i j) := by
  classical
  by_cases hj : j = targetState p
  · rw [if_pos hj]
    have he : {y : ℕ → State p |
        Preorder.frestrictLe (n+1) y ∈ avoidingPrefix p (n+1) ∧ y (n+1) = j} = ∅ := by
      ext y
      constructor
      · intro hy
        have hn := ((avoidingPrefix_succ_iff p n y).mp hy.1).2
        exact False.elim (hn (hy.2.trans hj))
      · intro hy
        exact False.elim hy
    rw [he, measure_empty]
  · rw [if_neg hj]
    have he : {y : ℕ → State p |
        Preorder.frestrictLe (n+1) y ∈ avoidingPrefix p (n+1) ∧ y (n+1) = j} =
        {y : ℕ → State p | Preorder.frestrictLe n y ∈ avoidingPrefix p n ∧ y (n+1) = j} := by
      ext y
      constructor
      · intro hy
        exact ⟨((avoidingPrefix_succ_iff p n y).mp hy.1).1, hy.2⟩
      · intro hy
        apply And.intro ((avoidingPrefix_succ_iff p n y).mpr ?_) hy.2
        exact ⟨hy.1, fun h => hj (hy.2.symm.trans h)⟩
    rw [he]
    exact skeleton_avoiding_next_sum p start n j

end
end CurieWeiss.Stochastic.CTMC
