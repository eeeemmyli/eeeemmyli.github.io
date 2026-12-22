module

import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonNextHistory
import CurieWeiss.Stochastic.CTMC.Frozen.HistoryKernel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Ordinary private source candidates; compilation and admission are coordinator-owned. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
open CurieWeiss.Physical

private theorem skeleton_next_cylinder (p : Parameters) (start : State p) (n : ℕ)
    (A : Set (∀ _ : Finset.Iic n, State p)) (B : Set (State p))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    skeletonLaw p start {y | Preorder.frestrictLe n y ∈ A ∧ y (n+1) ∈ B} =
      ∫⁻ h in A, embeddedKernel p (h ⟨n, by simp⟩) B
        ∂(skeletonLaw p start).map (Preorder.frestrictLe n) := by
  have he := congrArg (fun μ => μ (A ×ˢ B)) (skeleton_next_history p start n).symm
  rw [Measure.map_apply (by fun_prop) (hA.prod hB),
    Measure.compProd_apply_prod hA hB] at he
  simpa only [Set.preimage, Set.mem_prod, historyKernel, Kernel.comap_apply] using he

end
end CurieWeiss.Stochastic.CTMC
