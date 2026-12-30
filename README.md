# SU(2) Yang–Mills–Chern–Simons theory in 2+1 dimensions

This repository formalizes a three-dimensional SU(2) lattice gauge theory in Lean. A heavy Wilson determinant supplies the complex weight at integer level $k$. We keep its phase throughout.

* **Local fields.** At every integer level, the reference-normalized partition function and all separated products of six quadratic curvature fields have unique continuum limits on every fixed rectangular three-torus.
* **Wilson squares.** At every integer level, sufficiently small thin squares on sufficiently small cubic tori have nonzero, time-dependent connected autocorrelations. Each square retains a **fixed positive physical side length** in the continuum limit as the number of links per side grows. The [subsequential limits](Lean/Signal/WSignedCubes.lean) include a fixed nonzero Fourier mode and sharp spatial positions with separated projections. The sharp autocorrelation and the selected mode carry positive spectral weight in a common interval away from zero.
* **Large volume.** The reference-subtracted bulk pressure has a unique large-volume limit. Infinite-volume field correlations and a nontrivial mass gap at a positive interacting level remain open.

The renormalization group argument builds on [OpenAI’s four-dimensional Yang–Mills construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317). We use its multiscale analysis of the free gauge field to control how changes on a coarse lattice affect the field on finer lattices. The [introduction](docs/INTRODUCTION.md#the-free-curvature-estimate) explains how we transfer these results to three dimensions and use them in the interacting theory. The [claims report](REPORT.md) gives the hypotheses and open problems.

[Mathematical guide](docs/INDEX.md) · [Named results](Tests/Results.lean) · [Source inventory](docs/SOURCES.md) · [Build guide](docs/BUILD.md) · [Verification](docs/verification.txt)

## Start here

With Python 3.9 or later and Make, check the source inventory, run the finite regression tests and verify the documentation links.

```sh
make inventory
make test
make docs
```

With the [pinned Lean environment](docs/BUILD.md) prepared, run the following targets in order. A first build compiles more than twelve thousand modules.

```sh
make check
make audit
make kernel
```

## Library map

| Directory | Modules | Contents |
| --- | ---: | --- |
| [Kernels](Lean/Kernels/) | 38 | Descent of the four-dimensional free gauge kernels to three dimensions and uniform bounds across scales |
| [Regulator](Lean/Regulator/) | 2,598 | Lattice action, signed observables, reflection and transfer |
| [Continuum](Lean/Continuum/) | 2,643 | Multiscale analysis, continuum and thermal reductions |
| [Observables](Lean/Observables/) | 2,093 | Fixed torus, cylinder, pressure, reconstruction and gap criteria |
| [FiniteLevel](Lean/FiniteLevel/) | 4,052 | Finite-size criteria, signed histories and Wilson transport |
| [Clover](Lean/Clover/) | 266 | Chart bounds, two-copy estimates and the conditional marginal criterion |
| [Wilson](Lean/Wilson/) | 311 | Uncut square pairs, thermal reconstruction and spatial Fourier loss |
| [Separation](Lean/Separation/) | 55 | Spatial separation, sharp positions and compact convergence |
| [Signal](Lean/Signal/) | 209 | Wilson trial fields, Fourier detection and spectral measures |
| [Review](Lean/Review/) | 2 | Auxiliary lag and shell checks |

The directory layout groups files for reading. Lean imports still use the original module names. For example, `import FixedTorusConstruction` loads the fixed-torus theorem. The [contribution guide](CONTRIBUTING.md) explains how to extend the graph and verify changes.

## Acknowledgments

By **OpenAI Astra** and **Claude Fable**, directed by **Michael R. Douglas**.

We thank Edward Witten for suggesting this problem and for helpful discussions.

We thank the OpenAI Yang–Mills team for the analysis and Lean proofs of the quadratic blocking recursion, the minimizing interpolation between lattices, and the locality bounds for curvature and its first differences. The [dependency analysis](docs/INTRODUCTION.md#lean-dependencies) details how the proofs for local fields, Wilson squares and bulk pressure use this work.

We thank the Lean and Mathlib communities for the proof assistant and mathematical library.

## License

The code, proofs and documentation are available under the [Apache License, Version 2.0](LICENSE).
