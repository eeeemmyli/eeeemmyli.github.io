module

public import CurieWeiss.Canonical.WellEqPositiveWell
public import CurieWeiss.BirthDeathGreen

open Set Filter
open scoped Topology

namespace CurieWeiss.Physical
noncomputable section
@[expose] public section

structure Parameters where
  N : ℕ
  delta : ℝ
  N_pos : 0 < N
  N_even : Even N
  delta_pos : 0 < delta
  delta_le : delta ≤ 1 / 100

abbrev State (p : Parameters) := Fin (p.N + 1)

def beta (p : Parameters) : ℝ := 1 + p.delta

def K (p : Parameters) : ℝ := (p.N : ℝ) * p.delta ^ 2

def L (p : Parameters) : ℝ := (p.N : ℝ) * p.delta ^ 5

def h (p : Parameters) : ℝ := 2 / (p.N : ℝ)

def Cnormal (p : Parameters) : ℝ :=
  (2 : ℝ) ^ p.N * Real.sqrt (2 / (Real.pi * (p.N : ℝ)))

def s (p : Parameters) : ℝ := well p.delta p.delta_pos p.delta_le

def b (p : Parameters) : ℕ := p.N / 2

def position (p : Parameters) (i : State p) : ℝ := CurieWeiss.magnetization p.N i.val

def IsNearest (p : Parameters) (i : State p) : Prop :=
  ∀ j : State p, |position p i + s p| ≤ |position p j + s p|

abbrev Coordinate := Set.Icc (-1 : ℝ) 1

abbrev Edge (p : Parameters) := Fin p.N

abbrev Initial (p : Parameters) := {i : State p // IsNearest p i}

def F (p : Parameters) (x : Coordinate) : ℝ := (CurieWeiss.entropyPotential (beta p) x.val)

def V (p : Parameters) (x : Coordinate) : ℝ := (CurieWeiss.exactPotential p.N (beta p) x.val)

def U (p : Parameters) (x : Coordinate) : ℝ := (CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) x.val)

def a (p : Parameters) (x : Coordinate) : ℝ := (CurieWeiss.exactAmplitude p.N (beta p) x.val)

def H (p : Parameters) (x : Coordinate) : ℝ := (Real.cosh (beta p * x.val))

def omega (p : Parameters) (k : State p) : ℝ := (h p / Cnormal p * CurieWeiss.stateWeight p.N k.val (beta p))

def rho (p : Parameters) (k : Edge p) : ℝ := (Cnormal p / h p * CurieWeiss.edgeResistance p.N k.val (beta p))

def wellCoordinate (p : Parameters) : Coordinate :=
  ⟨s p, le_trans (by norm_num) (well_characterization p.delta p.delta_pos p.delta_le).1.1.1.le,
    (well_characterization p.delta p.delta_pos p.delta_le).1.1.2.le⟩

def wellF (p : Parameters) : ℝ := F p (wellCoordinate p)

def wellU (p : Parameters) : ℝ := U p (wellCoordinate p)

def WJ (p : Parameters) : ℝ := ∑ k ∈ Finset.range (b p), ((h p / Cnormal p * CurieWeiss.stateWeight p.N k (beta p)))

def RJ (p : Parameters) (i : Initial p) : ℝ := ∑ k ∈ Finset.Ico i.val.val (b p), ((Cnormal p / h p * CurieWeiss.edgeResistance p.N k (beta p)))

def WD (p : Parameters) : ℝ :=
  ∫ x in (-1 : ℝ)..0, ((CurieWeiss.exactAmplitude p.N (beta p) x) * (Real.cosh (beta p * x)))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) x)))

def RD (p : Parameters) (i : Initial p) : ℝ :=
  (p.N : ℝ) * ∫ x in position p i.val..0, (Real.cosh (beta p * x)) * Real.exp ((p.N : ℝ) * (CurieWeiss.adjustedPotential p.N (beta p) (CurieWeiss.exactPotential p.N (beta p)) x))

def GJ (p : Parameters) (i : Initial p) : ℝ :=
  ∑ k ∈ Finset.Ico i.val.val (b p),
    (Cnormal p / h p * CurieWeiss.edgeResistance p.N k (beta p)) *
      (∑ j ∈ Finset.range (k + 1),
        h p / Cnormal p * CurieWeiss.stateWeight p.N j (beta p))

def GD (p : Parameters) (i : Initial p) : ℝ :=
  (p.N : ℝ) * ∫ y in position p i.val..0, Real.exp ((p.N : ℝ) * (CurieWeiss.exactPotential p.N (beta p) y)) *
    (∫ x in (-1 : ℝ)..y, ((CurieWeiss.exactAmplitude p.N (beta p) x))⁻¹ * Real.exp (-((p.N : ℝ) * (CurieWeiss.exactPotential p.N (beta p) x))))

end
end
end CurieWeiss.Physical
