# Final release verification report

**PASS: all approved public targets and the fresh project-source verification have completed.** This is a review-ready source release, not an automatically published repository. The source-coverage and external-dependency limitations below remain explicit.

## Release surface and mathematical scope

The exact approved closeout comprises **25 files: 23 theorem declarations, one literal nearest-state definition, and one declaration-free import aggregate**. The approved payload SHA-256 is `b91f2353a5d47b0a637b0885eeb086dd1208828f7888a81ee10a2bc3d8b9347a`.

The selected public surface has **51 roots: 50 theorems and one definition**. It retains 23 Hybrid public theorems and four CTMC public theorems, in addition to the 24 new closeout interfaces. The selected source tree contains 537 mathematical modules and three examples. Root/declaration counts are not counts of all private implementation constants or all serialized kernel objects.

The correspondence inventory covers all **six named manuscript results** and 46 mathematical claim groups. The main comparison and crossover concern the manuscript's prescribed nearest-grid initial states, including every tie, for positive even N, 0<delta<=1/100, K=N delta² above a numerical threshold, and the joint limit delta->0, K->infinity. No extra K-versus-log-N growth condition is introduced.

The exact CTMC and reflected-diffusion mean first hitting times are genuine expectations under the actual constructed probability laws. They are identified separately with the deterministic Green sum and Green integral; the hitting times or their expectations are not defined to equal those expressions. The six generic reflected-source existence/uniqueness results range over all allowed initial values and arbitrary filtered probability spaces, under the explicit source predicates.

## What is established, and what is not

- The uniform logarithmic comparison, the three N delta⁵ crossover implications, the stronger small-signal consequences, physical-barrier normalization and the N delta⁴ physical-barrier regimes are covered for the prescribed nearest starts.
- The source-exact marginal proposition includes the sharp O(1/N) resistance error and all four two-sided comparisons. The common-envelope lemma covers F and the pure limiting potential, both saddle directions, the fixed remote gap and the full well window.
- **Supporting arbitrary-initial-value expectation (coverage item C1) is not covered.** The manuscript's supporting Green argument discusses E_v[tau] for arbitrary real v in [-1,0]. The located certified actual probabilistic mean identities specialize to the prescribed nearest-grid start. Generic-v existence/uniqueness and deterministic backward calculus do not constitute the missing generic-v expectation theorem. This limitation does not remove any initial state required by the named main theorem. At v=0 the hit time is zero, so no all-v strict positivity is asserted. Accordingly, **not every supporting probabilistic assertion in the manuscript is claimed formally covered**.
- The original shared uniform constant is supplied by a **family of certified results**: the deterministic joint-witness theorem chooses one C,c,K0 simultaneously for the Green estimates and scalar remainders; the separately certified actual mean identities rewrite those estimates for every supplied stochastic source. Neither single stochastic uniform export literally returns the scalar-expansion conjunct. No equality of unrelated existential witnesses is assumed, and no new combined standalone public declaration is claimed. The small-signal error uses the same c.
- The reflected-source convention is the exact approved **norm-dyadic-L² characterization** of the stochastic integral, with its literal coefficients, contact conditions and full supplied filtration. Its predicates do not assume MFPT/Green conclusions. No equivalence with every independently defined general Itô-integral convention is claimed.
- Cross-space law uniqueness is exported for the physical X-path marginal. It is not an independent public theorem about the full joint law of (W,X,R,I).
- The CTMC public results establish the actual generative path law, cadlag paths, hitting-time finiteness/integrability, exact initial generator and Green expectation identity. A separately certified general physical-time Markov/restart or strong Markov API is **not** claimed.

Manuscript source SHA-256: `60a296d10298ee2cb8bda00dd36e59105b99558736a5bb6e73c2b512e51b78e9`. Source correspondence is independently reviewed mathematical interpretation; the Lean kernel checks the exact elaborated Lean statements and proof terms, not an automatic formalization of the English or LaTeX text.

## Actual verification evidence

| Check | Actual result |
|---|---|
| Exact approved public closeout | 25 frozen files; 23 theorems + one literal definition + one import aggregate |
| Fresh source builds | 540/540 successful; 537 mathematical modules + three examples |
| Selected public ABI | 51 exact kinds/universe lists/types; literal definition body also matches |
| Transitive public axioms | Only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or custom axiom |
| Complete compiled inventory | 3,514 unique constants; 3,534 serialized occurrences; 20 identical cached duplicates |
| Explicit stock-kernel replay | All 540 modules accepted in 17 groups; no target already in a group's trusted import base |
| Execution records | All 559 recorded processes exit zero; complete logs retained |
| Fresh owned output parts | 2,700 newly built regular files; no inherited project-object symlinks |
| Integrity | Sources, configurations, verifier tools and external caches unchanged |
| Independent review | Source/scope review and finalized fresh-evidence review passed |
| Remote CI / normal network bootstrap | Not executed or claimed |

Raw finalized receipt SHA-256: `1344cbed7284e8cf9ac31d173a225886110887c17a792dcfe7d99b5d69176174`.

Fresh independent evidence review SHA-256: `52b93b0f2fbbe9b2ecf404e5bb2d0fad3672f795c3696a17b4642e58926ac117`.

The portable evidence map retains exact raw and projected hashes. Only literal machine-path prefixes are replaced by documented role tokens; full logs, declaration types, axioms, structural dependencies, execution exits and replay receipts are retained. The original raw evidence remains unchanged outside this release. The replay uses the pinned stock Lean kernel; no independently implemented second kernel is claimed.

## Reproducibility boundary

The pinned environment is Lean **4.36.0** and Mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**, with the locked dependency versions preserved. The fresh run starts without imported old project objects: selected mathematical sources are copied into the release tree, and newly produced project objects must come from the current source build. Pre-existing project build outputs are excluded rather than used as proof evidence. Historical unrelated campaign sources, rejected drafts and debugging material are excluded from the reader-facing mathematical tree.

External pinned dependency/toolchain caches are a separate boundary. The normal Lake/network bootstrap and the independent source origin of supplied external cache artifacts have **not** been tested. A completed direct project-source build with those caches must not be described as an independently reproduced build of every external dependency from source. Portable instructions and exact dependency integrity records accompany the package; their successful execution on another machine is a further claim requiring actual evidence.

## Rights and release action

Original copyright remains reserved pending an explicit licensing decision. Existing source notices and third-party dependency licenses remain intact. No upload, remote push, repository visibility change, public registry submission or automatic publication is authorized by preparing or verifying this package.

## Delivery and reproducibility records

Read `RESULT.json`, `EVIDENCE_BUNDLE.json`, `README.md`, the complete `evidence/` directory and the portable reviewer reports under `reviews/` (original and projected hashes in `INDEPENDENT_REVIEWS.json`). The repository-wide SHA-256 manifest binds the final delivered files. The source archive has a separate checksum and CRC validation. These are packaging checks, distinct from mathematical proof checking.

The examples `Examples/MainCrossover.lean` and `Examples/SourceExactIntermediate.lean`, and their `Examples.lean` aggregate, were included in the actual fresh build and kernel coverage. The first imports the genuine stochastic mean and crossover results. No theorem is certified from a `#check` alone.

All approved targets are complete; the broader C1 supporting expectation generalization, broader stochastic API/integral conventions and external-cache/bootstrap limits are not silently promoted to verified results. The mathematical statements, original manuscripts and prior certified work remain unchanged. No automatic publication, push, remote submission or licensing change has occurred.

The complete 1,125-file portable evidence projection was independently checked against all original records and logs: every raw/projected/decompressed hash matches, and the only substitutions are the four declared machine-path prefixes. Projection-review SHA-256: `1ddeff1273c059f66c5bb27e895f31b816a8a00925c030a12c260f5a081688c2`.
