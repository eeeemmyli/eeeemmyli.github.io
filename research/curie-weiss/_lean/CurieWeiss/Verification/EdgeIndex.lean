module

public import Lean.Elab.Tactic.Omega

public section

/-!
Arithmetic prerequisites for equation R8 of the inverse-conductance proof.
This file checks edge-index reflection and the integer numerator of the edge
midpoint. It does not assert reflection of the original real-valued
CurieWeiss.edgeConductance or CurieWeiss.edgeResistance definitions.
-/

set_option autoImplicit false

namespace CurieWeiss.Verification

/-- Reflection of an actual edge indexed by k < N. -/
def reflectedEdge (N k : Nat) : Nat := N - 1 - k

/-- Twice the spin count plus one minus N; dividing by N gives the midpoint. -/
def midpointNumerator (N k : Nat) : Int := 2 * (k : Int) + 1 - (N : Int)

theorem reflectedEdge_lt (N k : Nat) (hk : k < N) :
    reflectedEdge N k < N := by
  unfold reflectedEdge
  omega

theorem reflectedEdge_add (N k : Nat) (hk : k < N) :
    reflectedEdge N k + k + 1 = N := by
  unfold reflectedEdge
  omega

theorem reflectedEdge_involution (N k : Nat) (hk : k < N) :
    reflectedEdge N (reflectedEdge N k) = k := by
  unfold reflectedEdge
  omega

theorem midpointNumerator_reflection (N k : Nat) (hk : k < N) :
    midpointNumerator N (reflectedEdge N k) = -midpointNumerator N k := by
  unfold midpointNumerator reflectedEdge
  omega

#print axioms reflectedEdge_lt
#print axioms reflectedEdge_add
#print axioms reflectedEdge_involution
#print axioms midpointNumerator_reflection

end CurieWeiss.Verification
