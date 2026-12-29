# SU(2) Yang–Mills–Chern–Simons theory in 2+1 dimensions

What happens to the Wilson lattice construction when the Euclidean weight has a Chern–Simons phase? Here the gauge group is SU(2), spacetime is three-dimensional, and the phase comes from integrating out heavy Wilson fermions. We keep the full complex determinant. The central problem is to control cancellations as the cutoff is removed.

**[Start with the introduction for readers of OpenAI’s constructions](docs/INTRODUCTION.md).** The direct input from the four-dimensional Yang–Mills proof is a locality estimate for the free gauge field. We use it to control how a change in coarse curvature propagates to the fine lattice. Two further ideas handle the determinant. We carry two positive comparison integrals alongside the complex one during blocking, and we keep the fermion states at a time cut to recover reflection positivity.

**The main theorem** constructs continuum correlations at every integer level on every fixed rectangular three-torus. The observables are six local quadratic expressions in the curvature, represented by clovers. Products of any order converge at distinct physical points. The reference-subtracted bulk pressure also has a large-volume limit.

Infinite-volume clover correlations and a nontrivial physical mass gap at a positive interacting level remain open. A separate result for thin Wilson squares gives mean-normalized two-point functions along subsequences on sufficiently small cubic tori.

* The [claims report](REPORT.md) gives the precise restrictions and the estimates still needed.
* The [mathematical guide](docs/INDEX.md) groups the arguments by topic. The [source inventory notes](docs/SOURCES.md) describe the scope of this snapshot.
* The [build guide](docs/BUILD.md) explains the dependencies and checks. The [verification record](docs/verification.txt) describes this snapshot.
* [Named statements](Tests/Results.lean) gives a short list of theorem names. [YMCS.lean](YMCS.lean) imports the complete library.

## Start here

With Python 3.9 or later and Make, check the source inventory and run the finite regression tests.

```sh
make inventory
make test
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
| [Kernels](Lean/Kernels/) | 38 | Adapters for the three external YM kernel imports |
| [Regulator](Lean/Regulator/) | 2,598 | Lattice action, signed observables, reflection and transfer |
| [Continuum](Lean/Continuum/) | 2,643 | Multiscale analysis, continuum and thermal reductions |
| [Observables](Lean/Observables/) | 2,093 | Fixed torus, cylinder, pressure, reconstruction and gap criteria |
| [FiniteLevel](Lean/FiniteLevel/) | 4,052 | Finite-size criteria, signed histories and Wilson transport |
| [Clover](Lean/Clover/) | 266 | Chart bounds, two-copy estimates and the conditional marginal criterion |
| [Wilson](Lean/Wilson/) | 311 | Uncut square pairs, thermal reconstruction and spatial Fourier loss |
| [Separation](Lean/Separation/) | 11 | Abstract estimates for separated strips |
| [Review](Lean/Review/) | 2 | Auxiliary lag and shell checks |

The directory layout groups files for reading. Lean imports still use the original module names. For example, `import FixedTorusConstruction` loads the fixed-torus theorem. The [contribution guide](CONTRIBUTING.md) explains how to extend the graph and verify changes.
