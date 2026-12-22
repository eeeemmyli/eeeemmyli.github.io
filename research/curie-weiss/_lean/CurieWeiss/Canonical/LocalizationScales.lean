module

public import CurieWeiss.Canonical.Interface

open Set Filter MeasureTheory
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

def w (p : Parameters) : ℝ :=
  1 / Real.sqrt ((p.N : ℝ) * p.delta)

def q (p : Parameters) : ℝ :=
  Real.tanh ((1 + p.delta) / (p.N : ℝ))

end
end
end CurieWeiss.Physical
