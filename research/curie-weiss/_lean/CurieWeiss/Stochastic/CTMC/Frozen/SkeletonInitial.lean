module

import all CurieWeiss.StochasticResearch.GeneratorBounds
public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonLaw

/-! Author-approved CTMC driving data. Real-time CTMC and MFPT identification are separate obligations. -/
set_option autoImplicit false
open scoped BigOperators


namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section
open CurieWeiss.Physical


open MeasureTheory ProbabilityTheory

theorem skeleton_initial (p : Parameters) (start : State p) :
    (skeletonLaw p start).map (fun y => y 0) = Measure.dirac start := by
  have hp : (skeletonLaw p start).map (Preorder.frestrictLe 0) =
      (Measure.dirac start).map (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic 0) => State p)).symm := by
    unfold skeletonLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  let ev : (↥(Finset.Iic 0) → State p) → State p := fun q => q ⟨0, by simp⟩
  have hm : ((skeletonLaw p start).map (Preorder.frestrictLe 0)).map ev =
      (skeletonLaw p start).map (fun y => y 0) := by
    exact Measure.map_map (μ := skeletonLaw p start) (g := ev)
      (f := Preorder.frestrictLe (π := fun _ : ℕ => State p) 0)
      (by fun_prop) (by fun_prop)
  rw [← hm, hp]
  simp [Measure.map_dirac, ev]

end
end
end CurieWeiss.Stochastic.CTMC
