module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.CountableConstruction.FinitePrefixKernels
import Mathlib.Tactic.FunProp
import Lean.Elab.Tactic.Omega

   
                                                                               
                                                                            
                                                                               
  
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Preorder
open scoped MeasureTheory
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction
noncomputable section

private def extendHistory (n : ℕ) (q : History n × ℝ) : History (n + 1) :=
  fun j => if hj : j.val ≤ n then q.1 ⟨j.val, by simpa using hj⟩ else q.2

private theorem extendHistory_measurable (n : ℕ) : Measurable (extendHistory n) := by
  apply measurable_pi_lambda
  intro j
  dsimp [extendHistory]
  split_ifs <;> fun_prop

private theorem extendHistory_restrict (n : ℕ) (x : ℕ → ℝ) :
    extendHistory n (frestrictLe n x, x (n + 1)) = frestrictLe (n + 1) x := by
  funext j
  dsimp [extendHistory]
  split_ifs with hj
  · rfl
  · have he : j.val = n + 1 := by
      have hle : j.val ≤ n + 1 := Finset.mem_Iic.mp j.property
      omega
    simp only [frestrictLe_apply, he]

private theorem countablePrefixLaw_initial (μ₀ : Measure ℝ)
    (ρ : (n : ℕ) → Measure (History n × ℝ))
    [IsProbabilityMeasure μ₀] [∀ n, IsProbabilityMeasure (ρ n)] :
    (countablePrefixLaw μ₀ ρ).map (frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm := by
  letI : ∀ n, IsMarkovKernel (finitePrefixKernel n (ρ n)) :=
    fun n => finitePrefixKernel_markov n (ρ n)
  unfold countablePrefixLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]

private theorem countablePrefixLaw_prefix_matching (μ₀ : Measure ℝ)
    (ν : (n : ℕ) → Measure (History n))
    (ρ : (n : ℕ) → Measure (History n × ℝ))
    [IsProbabilityMeasure μ₀] [∀ n, IsProbabilityMeasure (ρ n)]
    (hzero : ν 0 = μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm)
    (hprefix : ∀ n, (ρ n).map Prod.fst = ν n)
    (hnext : ∀ n, (ρ n).map (extendHistory n) = ν (n + 1)) :
    ∀ n : ℕ, (countablePrefixLaw μ₀ ρ).map (frestrictLe n) = ν n := by
  intro n
  induction n with
  | zero => exact (countablePrefixLaw_initial μ₀ ρ).trans hzero.symm
  | succ n ih =>
      calc
        _ = ((countablePrefixLaw μ₀ ρ).map
            (fun x => (frestrictLe n x, x (n + 1)))).map (extendHistory n) := by
          rw [Measure.map_map (extendHistory_measurable n) (by fun_prop)]
          congr 1
          funext x
          exact (extendHistory_restrict n x).symm
        _ = ((countablePrefixLaw μ₀ ρ).map (frestrictLe n) ⊗ₘ
            finitePrefixKernel n (ρ n)).map (extendHistory n) := by
          rw [countablePrefixLaw_next_history]
        _ = (ν n ⊗ₘ finitePrefixKernel n (ρ n)).map (extendHistory n) := by rw [ih]
        _ = (ρ n).map (extendHistory n) := by
          rw [consistent_prefix_extension n (ν n) (ρ n) (hprefix n)]
        _ = ν (n + 1) := hnext n

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction
