# Manuscript-to-Lean theorem correspondence

The manuscript is identified by SHA-256 `60a296d10298ee2cb8bda00dd36e59105b99558736a5bb6e73c2b512e51b78e9`. Labels are stable across standalone and parent-document compilation. Complete statements and command bodies are in `THEOREM_COVERAGE.json`.

**Public proof admission and fresh project-source reproduction are complete.** The selected surface has 51 roots: 23 retained Hybrid public theorems, four retained CTMC public theorems, and 24 new interfaces (23 theorem constants and one definition). All 540 selected files rebuilt; all 51 root types/axioms and all 540 explicit module replays passed. Full inventory and independent evidence review passed. This coverage matrix retains the C1 supporting-generalization qualification; it is not a claim that every prose assertion is formalized.

## All named manuscript results

| Manuscript label | Exact public interface(s) | Scope |
|---|---|---|
| `thm:uniform-comparison` | `CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_uniform_comparison_and_small_signal`; `CurieWeiss.Hybrid.Deterministic.uniform_scalar_expansions` | Original domains and uniform witness order; stochastic and deterministic meanings distinguished in exact type. |
| `cor:crossover` | `CurieWeiss.Stochastic.ActualMFPT.stopped_q25`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_q25` | Original domains and uniform witness order; stochastic and deterministic meanings distinguished in exact type. |
| `cor:small-signal` | `CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_uniform_comparison_and_small_signal` | Original domains and uniform witness order; stochastic and deterministic meanings distinguished in exact type. |
| `lem:cw-envelope` | `CurieWeiss.Hybrid.Manuscript.manuscript_common_envelopes` | Original domains and uniform witness order; stochastic and deterministic meanings distinguished in exact type. |
| `prop:cw-marginal` | `CurieWeiss.Hybrid.Manuscript.manuscript_marginal_comparison` | Original domains and uniform witness order; stochastic and deterministic meanings distinguished in exact type. |
| `lem:cw-pair` | `CurieWeiss.Hybrid.actual_profile_pair` | Original domains and uniform witness order; stochastic and deterministic meanings distinguished in exact type. |

The source-exact marginal theorem includes the sharper C/N resistance error and all four two-sided comparisons. The common-envelope theorem treats F and the pure limiting potential, including both saddle directions, the fixed remote gap and the full well window. These are not weakened versions of the manuscript statements.

## Deterministic public coverage

- `CurieWeiss.Hybrid.residual_zero`
- `CurieWeiss.Hybrid.adjusted_eq_limiting_add_residual`
- `CurieWeiss.Hybrid.residual_hasDerivAt`
- `CurieWeiss.Hybrid.residual_uniform_bounds`
- `CurieWeiss.Hybrid.hybrid_joint_green_comparison`
- `CurieWeiss.Hybrid.actual_profile_pair`
- `CurieWeiss.Hybrid.Deterministic.root_inversion`
- `CurieWeiss.Hybrid.Deterministic.fixed_coordinate_phase_expansion`
- `CurieWeiss.Hybrid.Deterministic.barrier_in_well_coordinate`
- `CurieWeiss.Hybrid.Deterministic.residual_in_well_coordinate`
- `CurieWeiss.Hybrid.Deterministic.uniform_scalar_expansions`
- `CurieWeiss.Hybrid.Deterministic.limiting_barrier_pos`
- `CurieWeiss.Hybrid.Deterministic.green_q24`
- `CurieWeiss.Hybrid.Deterministic.green_q25`
- `CurieWeiss.Hybrid.Deterministic.uniform_green_comparison_and_small_signal`
- `CurieWeiss.Hybrid.Deterministic.green_eventual_lower_bounds`
- `CurieWeiss.Hybrid.Deterministic.physical_log_cosh_normalization`
- `CurieWeiss.Hybrid.Deterministic.physical_A_representation`
- `CurieWeiss.Hybrid.Deterministic.physical_well_geometry`
- `CurieWeiss.Hybrid.Deterministic.physical_barrier_comparison`
- `CurieWeiss.Hybrid.Deterministic.physical_barrier_crossover`
- `CurieWeiss.Hybrid.Deterministic.physical_green_barrier_comparison`
- `CurieWeiss.Hybrid.Deterministic.quartic_path_example`

## Four retained CTMC public theorems

- `CurieWeiss.Stochastic.CTMC.paths_cadlag` — `CurieWeiss.Stochastic.CTMC.Certified.PathsCadlag`.
- `CurieWeiss.Stochastic.CTMC.hitting_time_finite_and_integrable` — `CurieWeiss.Stochastic.CTMC.Certified.HittingTimeIntegrable`.
- `CurieWeiss.Stochastic.CTMC.initial_generator` — `CurieWeiss.Stochastic.CTMC.Certified.InitialGenerator`.
- `CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ` — `CurieWeiss.Stochastic.CTMC.Certified.JumpMeanEqualsGreen`.

These certify the actual generative construction's cadlag paths, finite/integrable genuine hitting times, exact initial generator and Green expectation identity. A general physical-time Markov/restart or strong Markov API is explicitly **not** part of this public certification.

## Actual stochastic and model public coverage

- `CurieWeiss.Stochastic.SourceDiffusion.stopped_source_solution_exists` (theorem).
- `CurieWeiss.Stochastic.SourceDiffusion.stopped_source_solution_pathwise_unique` (theorem).
- `CurieWeiss.Stochastic.SourceDiffusion.stopped_source_solution_cross_space_law_unique` (theorem).
- `CurieWeiss.Stochastic.SourceDiffusion.unstopped_source_solution_exists` (theorem).
- `CurieWeiss.Stochastic.SourceDiffusion.unstopped_source_solution_pathwise_unique` (theorem).
- `CurieWeiss.Stochastic.SourceDiffusion.unstopped_source_solution_cross_space_law_unique` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.nearest_source_initial_mem` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.nearestSourceInitial` (definition).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_first_hit_mean` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_q24` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_q25` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_eventual_lower_bounds` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_physical_barrier_log_comparison` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.stopped_quartic_path_example` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_first_hit_mean` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_uniform_comparison_and_small_signal` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_q24` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_q25` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_eventual_lower_bounds` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_physical_barrier_log_comparison` (theorem).
- `CurieWeiss.Stochastic.ActualMFPT.unstopped_quartic_path_example` (theorem).
- `CurieWeiss.Hybrid.Manuscript.manuscript_marginal_comparison` (theorem).
- `CurieWeiss.Hybrid.Manuscript.manuscript_common_envelopes` (theorem).

## Mathematical claim groups

The 46 groups below include unnamed expansions, normalization identities, endpoint/tail estimates and proof-level comparisons. An internal ingredient is not automatically a separate public theorem; the exact public proof dependency closure and its verification receipt determine the evidence.

| Source claim | Source lines | Public statement or proof role |
|---|---|---|
| model | 35–62 | Definition or checked internal mathematical ingredient; not individually exported. |
| barrier-definitions | 64–73 | Definition or checked internal mathematical ingredient; not individually exported. |
| thm:uniform-comparison | 75–88 | `CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_uniform_comparison_and_small_signal`; `CurieWeiss.Hybrid.Deterministic.uniform_scalar_expansions` |
| cor:crossover | 89–93 | `CurieWeiss.Stochastic.ActualMFPT.stopped_q25`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_q25` |
| cor:small-signal | 94–99 | `CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_uniform_comparison_and_small_signal` |
| exact-Green-representations | 100–108 | Definition or checked internal mathematical ingredient; not individually exported. |
| actual-MFPT-and-finiteness | 109–134 | `CurieWeiss.Stochastic.ActualMFPT.stopped_first_hit_mean`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_first_hit_mean`; `CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ` |
| normalization-and-central-Stirling | 136–142 | Definition or checked internal mathematical ingredient; not individually exported. |
| standing-uniformity-and-scales | 145–158 | Definition or checked internal mathematical ingredient; not individually exported. |
| finiteN-exact-algebra | 160–173 | Definition or checked internal mathematical ingredient; not individually exported. |
| residual-identities | 175–180 | `CurieWeiss.Hybrid.residual_zero`; `CurieWeiss.Hybrid.adjusted_eq_limiting_add_residual` |
| residual-derivative-and-uniform-remainder | 182–187 | `CurieWeiss.Hybrid.residual_hasDerivAt`; `CurieWeiss.Hybrid.residual_uniform_bounds` |
| center-and-cancellation | 189–192 | `CurieWeiss.Hybrid.residual_uniform_bounds` |
| aligned-density-identities | 194–198 | Definition or checked internal mathematical ingredient; not individually exported. |
| lem:cw-envelope | 205–213 | `CurieWeiss.Hybrid.Manuscript.manuscript_common_envelopes` |
| root-rounding-and-initial-domain | 215–225 | Definition or checked internal mathematical ingredient; not individually exported. |
| central-quartic-phase-proof | 226–240 | Definition or checked internal mathematical ingredient; not individually exported. |
| Gaussian-localization-and-shifted-tail | 242–256 | Definition or checked internal mathematical ingredient; not individually exported. |
| marginal-definitions | 258–266 | Definition or checked internal mathematical ingredient; not individually exported. |
| prop:cw-marginal | 267–275 | `CurieWeiss.Hybrid.Manuscript.manuscript_marginal_comparison` |
| profile-definitions | 277–286 | Definition or checked internal mathematical ingredient; not individually exported. |
| lem:cw-pair | 287–294 | `CurieWeiss.Hybrid.actual_profile_pair` |
| centered-phase-cubic-error | 296–303 | Definition or checked internal mathematical ingredient; not individually exported. |
| residual-local-variation | 305–309 | Definition or checked internal mathematical ingredient; not individually exported. |
| amplitude-profile-matching | 311–336 | `CurieWeiss.Hybrid.actual_profile_pair` |
| remote-endpoint-weights | 338–348 | Definition or checked internal mathematical ingredient; not individually exported. |
| symmetric-conductance-and-edge-matching | 350–367 | Definition or checked internal mathematical ingredient; not individually exported. |
| complete-cell-domain-geometry | 370–379 | Definition or checked internal mathematical ingredient; not individually exported. |
| actual-midpoint-quadrature | 381–389 | Definition or checked internal mathematical ingredient; not individually exported. |
| actual-common-reference-comparison | 391–405 | Definition or checked internal mathematical ingredient; not individually exported. |
| ordered-product-identities | 409–416 | Definition or checked internal mathematical ingredient; not individually exported. |
| weighted-ordered-deficits | 418–427 | Definition or checked internal mathematical ingredient; not individually exported. |
| Green-product-and-log-assembly | 429–448 | `CurieWeiss.Hybrid.hybrid_joint_green_comparison` |
| fixed-coordinate-scalar-expansion | 451–461 | `CurieWeiss.Hybrid.Deterministic.fixed_coordinate_phase_expansion` |
| integrated-scalar-expansions | 462–474 | `CurieWeiss.Hybrid.Deterministic.barrier_in_well_coordinate`; `CurieWeiss.Hybrid.Deterministic.residual_in_well_coordinate` |
| root-inversion-and-delta-expansions | 474–479 | `CurieWeiss.Hybrid.Deterministic.root_inversion`; `CurieWeiss.Hybrid.Deterministic.uniform_scalar_expansions` |
| refined-log-and-Q24 | 481–490 | `CurieWeiss.Hybrid.Deterministic.uniform_green_comparison_and_small_signal`; `CurieWeiss.Hybrid.Deterministic.green_q24`; `CurieWeiss.Stochastic.ActualMFPT.stopped_q24`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_q24` |
| positive-barrier-and-eventual-lower-bound | 491–494 | `CurieWeiss.Hybrid.Deterministic.limiting_barrier_pos`; `CurieWeiss.Hybrid.Deterministic.green_eventual_lower_bounds`; `CurieWeiss.Stochastic.ActualMFPT.stopped_eventual_lower_bounds`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_eventual_lower_bounds` |
| first-small-coefficient-and-sufficient-condition | 496–511 | `CurieWeiss.Hybrid.Deterministic.uniform_green_comparison_and_small_signal`; `CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_uniform_comparison_and_small_signal` |
| physical-well-geometry | 513–536 | `CurieWeiss.Hybrid.Deterministic.physical_well_geometry` |
| physical-A-and-logH | 538–542 | `CurieWeiss.Hybrid.Deterministic.physical_A_representation`; `CurieWeiss.Hybrid.Deterministic.physical_log_cosh_normalization` |
| physical-barrier-expansion-and-relative-error | 538–550 | `CurieWeiss.Hybrid.Deterministic.physical_barrier_comparison` |
| physical-barrier-three-regimes | 550–557 | `CurieWeiss.Hybrid.Deterministic.physical_barrier_crossover` |
| physical-barrier-prefactor-cancellation | 558–560 | `CurieWeiss.Hybrid.Deterministic.physical_green_barrier_comparison`; `CurieWeiss.Stochastic.ActualMFPT.stopped_physical_barrier_log_comparison`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_physical_barrier_log_comparison` |
| quartic-path-example | 561–562 | `CurieWeiss.Hybrid.Deterministic.quartic_path_example`; `CurieWeiss.Stochastic.ActualMFPT.stopped_quartic_path_example`; `CurieWeiss.Stochastic.ActualMFPT.unstopped_quartic_path_example` |
| reflected-diffusion-construction | 564–602 | `CurieWeiss.Stochastic.SourceDiffusion.stopped_source_solution_exists`; `CurieWeiss.Stochastic.SourceDiffusion.stopped_source_solution_pathwise_unique`; `CurieWeiss.Stochastic.SourceDiffusion.stopped_source_solution_cross_space_law_unique`; `CurieWeiss.Stochastic.SourceDiffusion.unstopped_source_solution_exists`; `CurieWeiss.Stochastic.SourceDiffusion.unstopped_source_solution_pathwise_unique`; `CurieWeiss.Stochastic.SourceDiffusion.unstopped_source_solution_cross_space_law_unique` |

## Important distinctions

- The uniform logarithmic estimate, scalar expansions and small-signal condition use jointly chosen constants. Error/L is not required for ordinary crossover.
- Exact Green representations become actual MFPT statements only through separate genuine stochastic expectation identities.
- Finite-N physical barriers retain their minimizer displacement and logcosh normalization; their N delta⁴ crossover is separate from the MFPT N delta⁵ scale.
- Generic existence and pathwise uniqueness retain arbitrary probability spaces and the explicitly supplied filtrations. Cross-space law uniqueness states equality of X-path laws, rather than an extra unexported full joint-law result.
- There are 23 legacy Hybrid public theorems, four retained CTMC public theorems, and 24 additional interfaces (23 theorems, one definition): 51 selected roots in total. These counts do not assert that all probability infrastructure is a public manuscript theorem.

The six generic source-model results are publicly admitted under their exact imported definitions. Those definitions contain no MFPT/Green assumption. Source correspondence is independent mathematical review; the kernel checks the Lean statements, not an automatic translation of the English or LaTeX manuscript. Normal Lake/network bootstrap and independent cache-source origin remain untested.


## Source-coverage qualification

All six named main results and the 51 selected public declarations have statement-correspondence reviews. This does **not** certify every explanatory assertion of the manuscript. In its Green-representation paragraph (lines119–134), the source discusses E_v tau=u(v) for arbitrary real v in [-1,0]. The actual probabilistic MFPT identities in this release are proved for every prescribed nearest-grid initial state, including ties. Generic-v backward calculus and source existence/uniqueness are proved, but they do not by themselves prove the generic-v expectation identity. That supporting generalization remains outside the completed formal coverage. The approved main comparison and crossover statements are unchanged and covered. Strict positivity belongs to their large-K domain; no arbitrary-initial-value positivity is claimed.

## Joint numerical witnesses

The source's shared comparison/scalar witnesses come from the retained joint deterministic theorem and exact MFPT identification. The same witnesses survive the mean-to-Green rewriting, with the scalar conjunct unchanged. Individual stochastic comparison exports omit that scalar conjunct; this table refers to the public result family, not to a nonexistent combined export.
