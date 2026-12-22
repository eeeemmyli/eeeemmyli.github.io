# Mathematical and formal dependency maps

This diagram records mathematical dependencies, not proof-completion evidence. The exact public types, elaborated dependencies and replay receipts are separate files under `verification/`.

```mermaid
flowchart TD
  P[Exact finite-size parameters and nearest starts] --> J[Heat-bath rates and genuine CTMC path law]
  P --> D[Exact moment-matched coefficients and reflected source model]
  P --> H[Hybrid common potentials and residual identities]
  J --> JT[Clock, hitting-time finiteness and integrability]
  JT --> JG[Actual CTMC mean equals GJ]
  D --> B[Continuous Brownian law and causal reflected solver]
  B --> I[Targeted stochastic integral, Ito and stopping arguments]
  I --> DG[Actual diffusion mean equals GD]
  B --> U[Generic stopped and unstopped existence and uniqueness]
  H --> L[Common geometry and actual local profiles]
  L --> Q[Shifted-lattice quadrature, Stirling matching and tails]
  Q --> M[Mass and resistance marginals]
  M --> O[Weighted ordered-product deficits]
  O --> G[Joint deterministic Green comparison]
  G --> LOG[Uniform logarithmic Green comparison]
  H --> S[Scalar expansions and physical-barrier normalization]
  S --> DC[Deterministic crossover and small-signal consequences]
  LOG --> DC
  JG --> A[Actual stochastic comparison and crossover]
  DG --> A
  LOG --> A
  DC --> A
```

The Hybrid proof does not substitute a previously certified DIRECT main comparison theorem for its central estimates. Applicable lower-level identities and analysis are reused. Neither a stochastic hitting time nor its expectation is defined to be its Green expression.

The common uniform constants are supplied by the retained joint deterministic producer. Actual expectation identities transfer its comparison conjunct without replacing those witnesses; the scalar conjunct remains available from the same producer. A separate existential theorem must not be silently identified with that joint statement.

## Formal evidence map

- `THEOREM_COVERAGE.json` records six named manuscript results, 46 claim groups and the selected public surface.
- `verification/declarations.json` fixes 51 public declaration kinds, universe parameters, exact type hashes and the literal nearest-state definition hash.
- `verification/evidence/PLAN.json` records the actual source import graph and source/configuration hashes.
- `verification/evidence/PROJECT_INVENTORY.json.gz` records complete project-owned compiled constants, structural dependencies and each selected root's project closure and external boundary.
- `verification/evidence/KERNEL_PLAN.json` records actual replay groups. A repeated cached theorem is kept within one group and accepted only when its entire constant information is identical.
- The complete individual build, type/axiom, inventory and kernel logs are retained in `verification/evidence/` after the fresh run finishes. Read the delivered `verification/RESULT.json` for actual completion.

A dependency edge or source label is not proof evidence. The final receipts distinguish completed proof checking from source-semantic review. The C1 arbitrary-initial-value supporting generalization remains outside completed formal coverage; see `SCOPE_AND_LIMITATIONS.md`.
