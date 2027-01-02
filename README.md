# SU(2) Yang–Mills–Chern–Simons theory in 2+1 dimensions

This repository formalizes a three-dimensional SU(2) lattice gauge theory in Lean. A heavy Wilson determinant supplies the complex weight at integer level $k$. We keep its phase throughout.

**Why believe this is Yang–Mills–Chern–Simons theory?** Existence of a continuum limit alone leaves open whether the Chern–Simons interaction survives removal of the regulator. To test this, we compute a [parity-odd continuum correlation](docs/INTRODUCTION.md#a-parity-odd-continuum-observable) in the full interacting gauge integral. The correlation vanishes identically in pure Yang–Mills. At levels $k=1$ and $k=-1$ on sufficiently small cubic tori, its leading short-distance coefficient changes sign with the level and agrees exactly with the [perturbative prediction for YM–CS](docs/continuum/MATCHING.md). This agreement gives strong quantitative evidence that the Chern–Simons term survives the continuum limit with the predicted level-one normalization.

* **Local fields.** At every integer level, the reference-normalized partition function and all separated products of six quadratic curvature fields have unique continuum limits on every fixed rectangular three-torus.
* **[Osterwalder–Schrader axioms](docs/OS-AXIOMS.md).** Separated field products satisfy reflection positivity at every integer level on a fixed torus. For $g_3^2=R=1$ and $k\ge 0$, we reconstruct a Hilbert space and Euclidean time evolution at fixed spatial volume. The full axioms on $\mathbb R^3$ remain open.
* **Wilson squares.** At every integer level, sufficiently small thin squares on sufficiently small cubic tori have nonzero, time-dependent connected autocorrelations. Each square retains a **fixed positive physical side length** in the continuum limit as the number of links per side grows. The [subsequential limits](Lean/Signal/WSignedCubes.lean) include a fixed nonzero Fourier mode and sharp spatial positions with separated projections. The sharp autocorrelation and the selected mode carry positive spectral weight in a common interval away from zero.
* **Parity-odd response.** For $k=0,\pm1$, [Lean proves](Lean/Matching/PhysicalParity.lean) that $d^5\mathrm{Im}\langle Q_{00}(d/2)Q_{01}(-d/2)\rangle_k\to -3kg_3^2/(32\pi^3)$ in the full normalized continuum theory. Take the mesh limit first, then $d=L/(8v\ell^u)$ with a chosen odd $\ell\ge32$, sufficiently small fixed $L$ and sufficiently large fixed $v$, as $u\to\infty$. The [strict signs](Lean/Matching/ContinuumParity.lean) distinguish levels $\pm1$ from pure YM3 at every coupling. Three linearized Maxwell–Chern–Simons fields give the same tree-level coefficient. In the local SU(2) action, [gauge invariance ties the cubic term to the quadratic one](docs/INTRODUCTION.md#a-parity-odd-continuum-observable). The leading coefficient does not test the cubic interaction independently. See the [paper proof](docs/continuum/PARITY-PROOF.md).
* **Large volume.** The reference-subtracted bulk pressure has a unique large-volume limit. Infinite-volume field correlations and a nontrivial mass gap at a positive interacting level remain open.

The overall organization of our ultraviolet analysis owes much to [OpenAI’s four-dimensional construction of Wilson Yang–Mills theory](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317). Our approach follows the tradition of [Tadeusz Bałaban’s constructive renormalization group for lattice gauge theories](#references). We draw extensively on OpenAI’s mathematical methods and Lean formalization, adapting them to the three-dimensional theory with a complex fermion determinant.

The [introduction](docs/INTRODUCTION.md#the-four-dimensional-yangmills-input) explains how we transfer the free gauge field estimates to three dimensions and use them in the interacting theory. The [claims report](REPORT.md) gives the hypotheses and open problems.

[Mathematical guide](docs/INDEX.md) · [Named results](Tests/Results.lean) · [Source inventory](docs/SOURCES.md) · [Build guide](docs/BUILD.md) · [Matching verification](docs/continuum/MATCHING-VERIFICATION.md) · [First release checks](docs/verification.txt)

## Open questions

The [research issues](https://github.com/math-commons/ym-cs/issues) give concrete targets for contributors. The [Osterwalder–Schrader tracker](https://github.com/math-commons/ym-cs/issues/19) connects the [infinite-volume limit](https://github.com/math-commons/ym-cs/issues/17), [short-distance bounds](https://github.com/math-commons/ym-cs/issues/10), [rotation covariance](https://github.com/math-commons/ym-cs/issues/11) and [clustering](https://github.com/math-commons/ym-cs/issues/18).

To test the interaction beyond the leading coefficient, try the [first non-Abelian correction](https://github.com/math-commons/ym-cs/issues/6). The [Monte Carlo project](https://github.com/math-commons/ym-cs/issues/8) needs no Lean. See the [contribution guide](CONTRIBUTING.md) for how to get started.

## Start here

With Python 3.9 or later and Make, check the source inventory, run the finite regression tests and verify the documentation links.

```sh
make inventory
make test
make docs
```

With the [pinned Lean environment](docs/BUILD.md) prepared, run these targets in order. A first build compiles 13,243 proof modules and the root.

```sh
make check
make audit
make kernel
```

All 85 modules of the [continuum parity proof](Lean/Matching/) are part of the library. The root exposes [the continuum coefficient](Lean/Matching/PhysicalParity.lean#L27) and [the bare integral](Lean/Matching/BareRatioCheck.lean#L18). Both appear in the [named checks](Tests/Results.lean).

A [cold project build and full verification](docs/continuum/MATCHING-VERIFICATION.md#integrated-library) passed on one machine with prebuilt external dependencies. LeanChecker replayed every proof module from its own imports. See the [build guide](docs/BUILD.md#planning-a-build) for timings and disk use. We welcome independent reproduction on a second machine.

## Library map

| Directory | Modules | Contents |
| --- | ---: | --- |
| [Kernels](Lean/Kernels/) | 38 | Descent of the four-dimensional free gauge kernels to three dimensions and uniform bounds across scales |
| [Regulator](Lean/Regulator/) | 2,598 | Lattice action, signed observables, reflection and transfer |
| [Continuum](Lean/Continuum/) | 2,643 | Multiscale analysis, continuum and thermal reductions |
| [Observables](Lean/Observables/) | 2,558 | Fixed torus, cylinder, pressure, parity test, reconstruction and gap criteria |
| [Matching](Lean/Matching/) | 85 | Fixed-cube comparison, determinant slope and the continuum parity coefficient |
| [FiniteLevel](Lean/FiniteLevel/) | 4,478 | Finite-size criteria, signed cluster estimates and Wilson transport |
| [Clover](Lean/Clover/) | 266 | Chart bounds, two-copy estimates and the conditional marginal criterion |
| [Wilson](Lean/Wilson/) | 311 | Uncut square pairs, thermal reconstruction and spatial Fourier loss |
| [Separation](Lean/Separation/) | 55 | Spatial separation, sharp positions and compact convergence |
| [Signal](Lean/Signal/) | 209 | Wilson trial fields, Fourier detection and spectral measures |
| [Review](Lean/Review/) | 2 | Auxiliary lag and shell checks |

The directory layout groups files for reading. Lean imports still use the original module names. For example, `import FixedTorusConstruction` loads the fixed-torus theorem. The [contribution guide](CONTRIBUTING.md) explains how to extend the graph and verify changes.

## Acknowledgments

Original work by **OpenAI Astra** and **Claude Fable**, directed by **Michael R. Douglas**.

We thank Edward Witten for suggesting this problem and for helpful discussions.

We thank the OpenAI Yang–Mills team for the analysis and Lean proofs of the quadratic blocking recursion, the minimizing interpolation between lattices, and the locality bounds for curvature and its first differences. The [dependency analysis](docs/INTRODUCTION.md#lean-dependencies) details how the proofs for local fields, Wilson squares and bulk pressure use this work.

We thank the Lean and Mathlib communities for the proof assistant and mathematical library.

We credit subsequent contributions by role, including new arguments, formalization, computation, exposition and review. Please tell us [what you contributed and which sources you used](CONTRIBUTING.md#sources-and-credit). We preserve credit for substantial contributions in the relevant file or the [source record](docs/SOURCES.md).

## References

* Tadeusz Bałaban, [The variational problem and background fields in renormalization group method for lattice gauge theories](https://doi.org/10.1007/BF01229381), *Communications in Mathematical Physics* **102** (1985), 277–309.
* Tadeusz Bałaban, [Ultraviolet stability of three-dimensional lattice pure gauge field theories](https://doi.org/10.1007/BF01229380), *Communications in Mathematical Physics* **102** (1985), 255–275.

## License

The code, proofs and documentation are available under the [Apache License, Version 2.0](LICENSE). See the [attribution notice](NOTICE) for the OpenAI Yang–Mills input.
