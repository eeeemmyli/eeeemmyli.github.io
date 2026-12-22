module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace CurieWeiss

noncomputable section

def magnetization (N k : ℕ) : ℝ :=
  2 * (k : ℝ) / (N : ℝ) - 1

def edgeMidpoint (N k : ℕ) : ℝ :=
  magnetization N k + 1 / (N : ℝ)

def upwardRate (N k : ℕ) (β : ℝ) : ℝ :=
  ((N : ℝ) - (k : ℝ)) / 2 *
    (1 + Real.tanh (β * edgeMidpoint N k))

def stateWeight (N k : ℕ) (β : ℝ) : ℝ :=
  (N.choose k : ℝ) *
    Real.exp (β * (N : ℝ) * magnetization N k ^ 2 / 2)

def edgeConductance (N k : ℕ) (β : ℝ) : ℝ :=
  upwardRate N k β * stateWeight N k β

def edgeResistance (N k : ℕ) (β : ℝ) : ℝ :=
  (edgeConductance N k β)⁻¹

end

end CurieWeiss
