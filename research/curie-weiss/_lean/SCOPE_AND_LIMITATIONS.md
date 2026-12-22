# Scope and limitations

## Exact mathematical domain

N is a positive even integer and 0<delta<=1/100. The exact finite-N heat-bath rates use one rate-one resampling clock per spin. The diffusion matches the instantaneous drift and variance of that process, with reflection at -1 and first absorption at zero. A nearest initial grid state is not chosen by an arbitrary tie-breaker: the statements cover every nearest state.

The uniform comparison uses K=N delta²>=K0. The crossover limits use delta->0 and K->infinity. They do not assume an additional relation between K and log N. The first small-discrepancy coefficient has a genuinely stronger error/L requirement and uses the same exponential constant as the uniform bound.

## Genuine stochastic identification

The CTMC path law, clock, state process and hitting time are probabilistic constructions. The diffusion source predicates prescribe an adapted continuous process, a contact regulator, the exact coefficients, an integral equation, and a norm-dyadic-L² characterization of the stochastic integral. They do not assume an expected hitting time, an MFPT representation, or a Green comparison. Existence, pathwise uniqueness, cross-space physical-path law uniqueness and the hitting-time expectations are separate mathematical results.

The raw filtration is retained; the generic theorems do not silently assume completion or right-continuity of that filtration. Their full hypotheses are the explicit `IsFilteredBrownian`, `IsStoppedSourceSolution` and `IsUnstoppedSourceSolution` definitions, not an unspecified general SDE convention. Probability laws are over continuous paths, and hitting times take values in extended nonnegative reals; almost-sure finiteness is established before passing to real-valued expectations.

For the unstopped extension the coefficients are projected onto [-1,0]. This is a definite source-model convention outside the physical interval, not a different heat-bath model. Stopping at the process's own first zero gives the intended physical diffusion. Stopped results hold the path at zero afterward.

The selected surface now has 51 public roots (50 theorems and one definition). The public closeout is admitted; fresh project-source reproduction has completed using pinned external caches. The four retained CTMC results state cadlag paths, hitting-time finiteness/integrability, the exact initial generator and the actual Green expectation identity. **They do not certify a general physical-time Markov/restart or strong Markov API.**

## What is not claimed

- No independent theorem asserting all conceivable Itô-integral formulations are interchangeable. The exact norm-dyadic-L² source convention and the proved construction/identification bridges determine the scope.
- No separately exported full joint-law theorem for (W,X,R,I). The public cross-space law result states equality of the physical X-path laws. Pathwise uniqueness concerns the full X,R,I triple on a common Brownian source.
- No general strong Markov, semimartingale, reflected-SDE or optional-stopping library beyond the proved results required here.
- No claim that machine checking establishes novelty, completeness of the literature comparison, or the correctness of numerical experiments not included in the verified sources.
- No inference of an iff accuracy theorem merely from a theorem title. The exact exported crossover implications and their quantifiers are authoritative.

The deterministic proof route uses the Hybrid comparison. Stochastic constructions and uniqueness arguments may use a different rigorous route from an informal Picard sketch in the appendix. Source correspondence concerns the mathematical models and conclusions; it is not a claim that every prose proof step is reproduced verbatim.

## Evidence and reproducibility

Public proof admission and fresh project-source reproduction have completed with native/exact-type/axiom/dependency/kernel checks and independent review. The direct source build covers 537 mathematical modules and three examples, all from an initially empty project prefix. All 51 selected public roots and 3,514 unique project constants are covered by the delivered inventories and replay records. The machine-readable receipts bind the exact sources, fresh objects, toolchain and checks. This completion does not imply the broader external dependency reconstruction or natural-language certification excluded below.

The direct verification environment uses supplied pinned dependency artifacts. A normal Lake/network bootstrap and independent cache-source origin have not been tested. The earlier deterministic validation also used a supplied read-only dependency cache and did not establish an independently verified origin of that external cache or a normal network/source bootstrap. A newer release may improve that evidence only after actually executing and recording the checks. Do not erase the historical limitation or imply it has been resolved by documentation.

Only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` are permitted in the certified theorem closure. Actual audits, not this statement of policy, must establish that no `sorryAx` or custom axiom enters a released result.

Source fidelity is a separate reviewed mathematical judgment. The kernel checks Lean syntax, statements and proof terms; it does not certify an automatic translation of the English or LaTeX manuscript. Exact models, quantifier order, source domains and the source-integral convention must be read together with the correspondence record.


## Source-coverage qualification

All six named main results and the 51 selected public declarations have statement-correspondence reviews. This does **not** certify every explanatory assertion of the manuscript. In its Green-representation paragraph (lines119–134), the source discusses E_v tau=u(v) for arbitrary real v in [-1,0]. The actual probabilistic MFPT identities in this release are proved for every prescribed nearest-grid initial state, including ties. Generic-v backward calculus and source existence/uniqueness are proved, but they do not by themselves prove the generic-v expectation identity. That supporting generalization remains outside the completed formal coverage. The approved main comparison and crossover statements are unchanged and covered. Strict positivity belongs to their large-K domain; no arbitrary-initial-value positivity is claimed.
