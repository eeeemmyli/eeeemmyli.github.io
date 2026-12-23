# Near-critical Curie–Weiss hitting times

Lean 4 formalization of the project that characterizes the crossover scale for the diffusion approximation of mean hitting times in the near-critical Curie–Weiss model.

[Verification report](FINAL_REPORT.md) · [Verification result](RESULT.json) · [Declarations](declarations.json) · [Source manifest](sources.json)

**Ruiyu Li** · [Paper draft](https://eeeemmyli.github.io/research/curie-weiss/paper-draft.pdf) · [Download full project (ZIP, 18.3 MB)](https://eeeemmyli.github.io/research/curie-weiss/lean-v1/download.html) · [Main example](../Examples/MainCrossover.lean) · [Theorem correspondence](../THEOREM_COVERAGE.md)

The formalization includes machine-checked proofs of the main comparison theorem, its two corollaries, and three intermediate results.

## Results

We study the accuracy of diffusion approximations for mean hitting times in the near-critical Curie–Weiss model. Let $N$ be a positive even integer and $\beta=1+\delta$ the inverse temperature. We compare the magnetization jump process with a diffusion constructed by matching its exact finite-$N$ infinitesimal drift and variance.

Let $T_J$ and $T_D$ denote their respective mean hitting times of zero, starting from the same lattice point nearest the negative minimum of the free energy. The main results are:

**Uniform comparison (Theorem 2.1).** For $0<\delta\leq 1/100$ and $N\delta^2$ sufficiently large, we obtain the uniform estimate

$$
\begin{aligned}
\log\frac{T_J}{T_D}
={}&\frac{3}{40}N\delta^5
-\frac{27}{200}N\delta^6
-\frac{3}{8}\delta^4\\
&+O\left(N\delta^7+\delta^5+N^{-1}+e^{-cN\delta^2}\right).
\end{aligned}
$$

**Crossover regimes (Corollary 2.2).** As $\delta\to0^+$ and $N\delta^2\to\infty$,

$$
\frac{T_J}{T_D}\longrightarrow
\begin{cases}
1, & N\delta^5\to0,\\
\exp\left(\frac{3\ell}{40}\right), & N\delta^5\to\ell\in(0,\infty),\\
+\infty, & N\delta^5\to\infty.
\end{cases}
$$

**Small-signal asymptotics (Corollary 2.3).** In the same limit, when $N\delta^5\to0$ and $N^{-1}+e^{-cN\delta^2}=o(N\delta^5)$ with the same $c$ as in Theorem 2.1, we further obtain

$$
\frac{T_J}{T_D}-1\sim\frac{3}{40}N\delta^5.
$$

## From the paper to Lean

The following table lists the main results of the paper and their corresponding Lean formalizations.

| Paper | Result | Lean formalization |
|---|---|---|
| Theorem 2.1 | Uniform comparison | [Comparison](../CurieWeiss/Stochastic/CertifiedCloseout/Main/StoppedUniformComparisonAndSmallSignal.lean) · [Scalar expansions](../CurieWeiss/Hybrid/Frozen/DeterministicCloseout/UniformScalarExpansions.lean) |
| Corollary 2.2 | Three crossover regimes | [Stopped](../CurieWeiss/Stochastic/CertifiedCloseout/Main/StoppedQ25.lean) · [Unstopped](../CurieWeiss/Stochastic/CertifiedCloseout/Main/UnstoppedQ25.lean) |
| Corollary 2.3 | Small-signal asymptotics | [Comparison and small-signal limits](../CurieWeiss/Stochastic/CertifiedCloseout/Main/StoppedUniformComparisonAndSmallSignal.lean) |
| Lemma 4.1 | Uniform potential bounds | [Potential bounds](../CurieWeiss/Stochastic/CertifiedCloseout/Manuscript/ManuscriptCommonEnvelopes.lean) |
| Proposition 5.1 | Comparison of the well and saddle factors | [Marginal comparison](../CurieWeiss/Stochastic/CertifiedCloseout/Manuscript/ManuscriptMarginalComparison.lean) |
| Lemma 5.2 | Local profile comparison | [Profile comparison](../CurieWeiss/Hybrid/Frozen/ActualProfilePair.lean) |

A detailed correspondence between the paper and the Lean declarations is available in [THEOREM_COVERAGE.md](../THEOREM_COVERAGE.md).

## Scope

The formalization includes the stochastic constructions of both processes, their exact mean hitting-time representations, and the asymptotic comparison of these representations. The diffusion hitting-time identity is established for all nearest-grid initial states considered in the main results, including ties. The extension to arbitrary initial points in $[-1,0]$ is not formalized. Further details are available in [SCOPE_AND_LIMITATIONS.md](../SCOPE_AND_LIMITATIONS.md).

## Building and verification

The project uses Lean `v4.36.0` and Mathlib, with dependencies pinned in [lake-manifest.json](../lake-manifest.json).

With the pinned dependencies installed, run the following from the Lean project root.

```bash
lake build
lake env lean Examples/MainCrossover.lean
```

All 540 modules have been compiled and checked by the Lean kernel. The formalization contains no `sorry`, `admit`, or custom axioms. The 50 selected theorems and one definition depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Further details are available in [VERIFICATION_STATUS.md](../VERIFICATION_STATUS.md). The [full project archive](https://eeeemmyli.github.io/research/curie-weiss/lean-v1/download.html) includes the original verification logs and manifests.

The Lean formalization was developed with the assistance of AI coding agents.

## Citation

If you use this work, please cite the manuscript:

> Ruiyu Li. *The Diffusion-Approximation Crossover for Near-Critical Curie–Weiss Hitting Times*. 2026. [PDF](https://eeeemmyli.github.io/research/curie-weiss/paper-draft.pdf)

## License

Copyright © 2026 Ruiyu Li. All rights reserved.

See [COPYRIGHT.md](../COPYRIGHT.md) and [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md).
