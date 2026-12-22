> This directory is for browsing the Lean sources. For the original package, including the SHA-256 manifest and verification evidence, [download the full ZIP from the project page](https://eeeemmyli.github.io/research/curie-weiss/#lean).

# Diffusion-approximation crossover for near-critical Curie–Weiss hitting times

Lean 4 formalization accompanying *The Diffusion-Approximation Crossover for Near-Critical Curie–Weiss Hitting Times*.

The project compares the actual mean first hitting time (MFPT) of the Curie–Weiss continuous-time heat-bath magnetization process with that of its exact finite-size moment-matched reflected diffusion. The proof first compares exact deterministic Green representations and then identifies them with expectations of genuine stochastic hitting times.

## Mathematical results

Write beta=1+delta, K=N delta², and L=N delta⁵. The model has positive even N, 0<delta<=1/100, one update clock of rate one per spin, reflection at -1 for the diffusion, and absorption at zero. Both models start at any grid point nearest the negative entropy well, including either nearest-state tie.

The central estimate is uniform in these parameters and starts. For numerical constants C,c,K0>0 and K>=K0,

```
|log(T_J/T_D) - N D_infinity(delta) + beta B_delta|
    <= C (1/N + exp(-c K)).
```

The scalar terms satisfy uniformly

```
D_infinity(delta) = 3 delta^5/40 - 27 delta^6/200 + O(delta^7),
B_delta          = 3 delta^4/8 + O(delta^5).
```

Consequently, as delta decreases to zero and K tends to infinity:

- L->0 gives T_J/T_D->1.
- L->ell>0 gives T_J/T_D->exp(3 ell/40).
- L->infinity gives log(T_J/T_D)/L->3/40 and T_J/T_D->infinity.

Identifying the first coefficient of the small discrepancy requires the additional error condition `(1/N+exp(-cK))/L -> 0`, using the same c as the uniform estimate. The ratio coefficient also requires L->0. These stronger hypotheses are not required for the three basic crossover regimes.

Other results include exact local profile inequalities, sharp resistance and stationary-mass comparisons, weighted ordered-product deficits, finite-size barrier normalization, and the distinct physical-barrier crossover at N delta⁴. The physical-barrier correction cancels a normalization term in the logarithmic hitting-time ratio; simply comparing physical barriers would miss this mechanism.

## Public interfaces

The selected public surface contains **51 roots: 50 theorems and one definition**. This comprises 23 retained Hybrid public theorems, four retained CTMC public theorems, and 24 newly admitted interfaces (23 theorems and one nearest-state definition). The new results include six generic reflected-source existence/uniqueness results, genuine diffusion MFPT identities, stopped and unstopped stochastic comparison/crossover results, and two source-exact deterministic intermediate statements.

Key imports and names:

```lean
import CurieWeiss.Stochastic.CertifiedCloseout.Main
import CurieWeiss.Stochastic.CTMC.Certified.InitialGenerator
import CurieWeiss.Stochastic.CTMC.Certified.PathsCadlag

#check CurieWeiss.Stochastic.CTMC.paths_cadlag
#check CurieWeiss.Stochastic.CTMC.initial_generator
#check CurieWeiss.Stochastic.CTMC.hitting_time_finite_and_integrable
#check CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ
#check CurieWeiss.Stochastic.ActualMFPT.stopped_first_hit_mean
#check CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal
#check CurieWeiss.Stochastic.ActualMFPT.stopped_q25
#check CurieWeiss.Stochastic.ActualMFPT.unstopped_first_hit_mean
#check CurieWeiss.Stochastic.ActualMFPT.unstopped_q25
```

See `THEOREM_COVERAGE.md` and `THEOREM_COVERAGE.json` for manuscript labels, complete statement scopes, and exact public names. The mathematical and compiled dependency maps are described in `docs/DEPENDENCY-GRAPH.md`.

## Stochastic-model scope

The CTMC is constructed from a genuine path probability law using the exact finite-N rates. Its hitting time is a genuine first hit, not a name for a Green expression. The reflected-diffusion source predicates specify continuous adapted paths, the exact projected coefficients and regulator contact, and a stochastic integral characterized by norm convergence of dyadic sums in L². They contain no expected-hitting-time or Green-identity assumption. Both stopped and unstopped source models are represented; the unstopped model uses projection of the coefficients outside the physical interval, and agrees with the physical model until the first hit of zero.

The generic statements quantify over arbitrary probability spaces and filtrations satisfying the explicit filtered-Brownian/source predicates. All six generic model results are now publicly admitted. Cross-space law uniqueness is exported for the physical X-path law. Do not read it as a separately exported theorem about the full joint law of driver, path, regulator and stochastic integral. The CTMC public generator theorem identifies the initial infinitesimal generator of its actual path law; no separately certified general physical-time Markov/restart or strong Markov API is claimed.

## Build and verification

Pinned environment:

- Lean **4.36.0**.
- Mathlib revision **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**.

Use the committed toolchain and dependency lockfile; do not update dependencies when reproducing a fixed release. From the repository root, after installing the exact locked dependencies and their matching caches, the standard Lake build is:

```sh
lake build
lake env lean Examples/MainCrossover.lean
```

The independent verifier rebuilds every released project module in a new output tree, excluding all existing CurieWeiss and Examples objects. With the pinned dependencies already installed:

```sh
mkdir -p .lake/build/lib/lean
lake env python3 scripts/verify.py --output ../cw-verification-run
```

Alternatively provide existing pinned dependency-cache roots with repeated `--dependency-root` arguments. The verifier never downloads, upgrades, deletes, or recompiles dependency caches. Its output directory must be new and outside this source tree. `--plan-only` is a planning check; `--skip-kernel` is diagnostic and cannot yield complete verification. The verifier requires Python 3.11+ on macOS or Linux (POSIX file locking). The ordinary network/Lake dependency-bootstrap route has not been exercised by this release run; the tested route uses existing pinned dependency caches.

The first example imports and checks the actual stochastic MFPT and crossover interfaces. A second example checks the deterministic source-exact intermediate statements.

**Fresh project-source verification is complete.** All 540 modules (537 mathematical modules and three examples) rebuilt successfully; all 51 selected public declarations passed exact kind, universe, type and axiom checks. The complete inventory contains 3,514 unique project constants; all 540 modules passed explicit kernel replay in 17 groups. Independent evidence review passed. Source, configuration, verification tools and external caches remained unchanged. See [the final report](verification/FINAL_REPORT.md), [machine receipt](verification/RESULT.json) and `VERIFICATION_STATUS.md`. This is a source rebuild using pinned external caches; normal Lake/network bootstrap and independent cache-source origin remain untested.

## Limitations and rights

See `SCOPE_AND_LIMITATIONS.md`, `ERRATA_AND_DEVIATIONS.md`, and `COPYRIGHT.md`. The formalization verifies the exact stated mathematical objects; it is not a general-purpose stochastic-analysis library, a numerical experiment archive, or an originality assessment. Manuscript-to-Lean correspondence is independently reviewed, but the kernel does not formalize the English or LaTeX text itself. Historical proof attempts and internal audit material are kept separate from reader-facing certified sources. The manuscript source is identified by its hash; redistribution of its full text is a separate rights decision.

No publication, remote push, or external registry submission is implied by preparing this repository. Original project contributions remain under reserved copyright pending a licensing decision; third-party dependency rights are unchanged.

## Source-coverage qualification

The main comparison/crossover statements use the prescribed nearest-grid starts and are covered. The manuscript also gives a supporting arbitrary-initial-value expectation argument; its generic-v probabilistic identity is not separately formalized here. See `THEOREM_COVERAGE.md`. No claim is made that every sentence of the manuscript is kernel-verified.

## Stopping convention and joint witnesses

The full CTMC kernel is preserved at every state, including zero. Absorption for the hitting problem is imposed by stopping at the target, not by changing the full embedded kernel. Drift and variance matching refers to the specified finite-N local coefficients on the physical comparison interval. The unstopped diffusion uses the explicit projected extension outside that interval.

The manuscript's combined uniform comparison and scalar bounds are represented by the retained joint deterministic theorem together with the exact stochastic MFPT identities. That joint producer supplies the same numerical witnesses before all model parameters; independent existential constants are not identified by assumption. The individual stochastic comparison export does not itself include the omitted scalar conjunct.
