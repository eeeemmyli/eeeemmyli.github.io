module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Canonical.LocalizationScales
import all CurieWeiss.Stochastic.VerificationSupport.ManuscriptCommonEnvelope

set_option autoImplicit false
open MeasureTheory Set CurieWeiss.Physical
namespace CurieWeiss.Hybrid.Manuscript
noncomputable section
@[expose] public section

public theorem manuscript_common_envelopes :
    ∃ C c K0 : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K0 ∧
      ∀ (p : CurieWeiss.Physical.Parameters)
        (i : CurieWeiss.Physical.Initial p),
      K0 ≤ CurieWeiss.Physical.K p →
      ∀ Φ : ℝ → ℝ,
      (Φ = CurieWeiss.entropyPotential (CurieWeiss.Physical.beta p) ∨
        Φ = (fun x : ℝ => ∫ y in (0 : ℝ)..x,
          CurieWeiss.reducedSlope (CurieWeiss.Physical.beta p) y)) →
      (∀ x : ℝ, -1 ≤ x → x ≤ 0 →
        c * p.delta * (x + CurieWeiss.Physical.s p) ^ 2 ≤
          Φ x - Φ (CurieWeiss.Physical.s p)) ∧
      (∀ x : ℝ, CurieWeiss.Physical.position p i.val ≤ x → x ≤ 0 →
        c * p.delta * x ^ 2 ≤ -Φ x ∧ -Φ x ≤ C * p.delta * x ^ 2) ∧
      (∀ x : ℝ, -1 ≤ x → x ≤ -(1 / 2 : ℝ) →
        c ≤ Φ x - Φ (CurieWeiss.Physical.s p)) ∧
      (∀ x : ℝ, |x + CurieWeiss.Physical.s p| ≤ CurieWeiss.Physical.w p →
        Φ x - Φ (CurieWeiss.Physical.s p) ≤ C / (p.N : ℝ)) := by
  exact CurieWeiss.Stochastic.ReflectedDiffusionResearch.actual_source_exact_common_envelopes
end
end
end CurieWeiss.Hybrid.Manuscript
