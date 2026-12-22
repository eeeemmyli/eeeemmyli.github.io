module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Canonical.LocalizationScales
import all CurieWeiss.Stochastic.VerificationSupport.ManuscriptMarginalComparison

set_option autoImplicit false
open MeasureTheory Set CurieWeiss.Physical
namespace CurieWeiss.Hybrid.Manuscript
noncomputable section
@[expose] public section

public theorem manuscript_marginal_comparison :
    ∃ C c a K0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < a ∧ 1 ≤ K0 ∧
      ∀ (p : Parameters) (i : Initial p), K0 ≤ K p →
      let WJc := Real.exp ((p.N : ℝ) * wellF p) * WJ p
      let WDc := Real.exp ((p.N : ℝ) * wellU p) * WD p
      |WJc / WDc - 1| ≤ C * (1 / (p.N : ℝ) + Real.exp (-c * K p)) ∧
      |RJ p i / RD p i - 1| ≤ C / (p.N : ℝ) ∧
      a * w p ≤ WJc ∧ WJc ≤ C * w p ∧
      a * w p ≤ WDc ∧ WDc ≤ C * w p ∧
      a * (p.N : ℝ) * w p ≤ RJ p i ∧ RJ p i ≤ C * (p.N : ℝ) * w p ∧
      a * (p.N : ℝ) * w p ≤ RD p i ∧ RD p i ≤ C * (p.N : ℝ) * w p := by
  exact CurieWeiss.Stochastic.VerificationSupport.ManuscriptMarginalComparison.actual_source_exact_marginal_comparison
end
end
end CurieWeiss.Hybrid.Manuscript
