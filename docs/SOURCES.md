# Scope and source provenance

For new work, see [sources and credit](../CONTRIBUTING.md#sources-and-credit) and the [worked example](PROVENANCE-EXAMPLE.md). Record substantial contributions here or next to the work. Include the agreed name or handle, role, pull request, affected files, mathematical sources, implementation sources, tools and applicable terms.

For the original release, the AI systems OpenAI Astra and Claude Fable developed the mathematics and Lean formalization under the direction of Michael R. Douglas. The [citation file](../CITATION.cff) records the project credits. The code, proofs and documentation are licensed under the [Apache License, Version 2.0](../LICENSE).

OpenAI-YM is a separately installed [Lean dependency](INTRODUCTION.md#lean-dependencies). Its original project code uses the [Apache License, Version 2.0](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/LICENSE), the same license as YM–CS. The pinned distribution records [attribution notices](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/NOTICE) and [third-party licenses](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/THIRD_PARTY.md). The YM–CS [attribution notice](../NOTICE) identifies this dependency. [FaceRows4](../Lean/Kernels/FaceRows4.lean#L1-L3) imports three distinct free gauge field modules. [Projection](../Lean/Kernels/Projection.lean#L1) also imports `Traffic`.

The first release contains 12,267 proof modules, the [root module](../YMCS.lean) and 160 Lean test files. It covers the YM–CS construction, including clover fields and Wilson squares. Comparison with other regulators is outside its scope. All local proof modules are ordinary files in this tree. The working directories used during research are unnecessary to build it. External Lean libraries are listed in the [build guide](BUILD.md).

The [source inventory](../proofs.sha256) identifies the Lean proof and test files by their bytes in this repository. The [library map](../README.md) groups modules by subject. Lean imports use flat module names. We kept the original whitespace of the research sources to preserve their hashes.

| Source group | What was included |
| --- | --- |
| Original continuum inventory | 5,426 files, comprising 5,268 proof modules and 158 audit and replay scripts. The 38 kernel adapters are part of this dependency graph. |
| Supporting regulator modules | 11 additional sources pinned by the continuum checker |
| Observable development | 2,093 modules including the fixed-torus construction, cylinder, pressure and conditional plane theory |
| Finite-level development | All 4,052 proof modules in its frozen proof list |
| Clover fields | 266 modules on chart bounds, two-copy estimates and the marginal criterion |
| Wilson squares | 311 modules on square pairs, thermal reconstruction and spatial Fourier analysis |
| Spatial separation | 55 modules on separated projections, sharp offsets and compact convergence |
| Wilson signals | 209 modules on the trial estimate, Fourier modes and spectral measures |
| Auxiliary checks | Two review modules for the lag and shell arguments |
| Assembly | [Root import](../YMCS.lean), [selected statements](../Tests/Results.lean), [extension signatures](../Tests/Signatures.lean), build drivers and documentation |

The [verification record](verification.txt) distinguishes the first release and the subsequent parity work. The latter adds 399 proof modules to the first release, comprising 132 in Observables and 267 in FiniteLevel. See the [two-clover test](continuum/PARITY.md), [multiscale estimates](continuum/CLUSTER-REMAINDER.md) and [propagation through the interacting integral](continuum/PROPAGATION.md). The check drivers under [tools](../tools/) run separately from the mathematical library.

## Historical inventory fingerprints

These SHA-256 digests identify the source manifests used during assembly. The historical manifests and their unrelated artifacts are outside the repository.

| Inventory | Digest |
| --- | --- |
| Continuum sources | `b58b670ffdbd2c37a978921b2d70ce8214f0082f30f159437fe5ed827042b464` |
| Finite-level results | `b5dafca988d48bf2d9d41f434a8d04bb2a3383edf45289bbbffdd3cba5edfd9e` |
| Clover, Wilson and separation results | `8e219e83a6d045333bad85d078c5da745885fc55c070fda89711eb1f23ff293a` |

The original continuum source hashes and support pins were checked. The observable files matched the source copies retained with their objects. All imported finite-level proofs matched the frozen manifest. The research manifest for clover fields, Wilson squares and spatial separation covers 266, 311 and 11 modules respectively. All listed sources matched. The 1,360 printed signatures from those lists match the [recorded digest](../Tests/signatures.sha256).

After the initial parity work at `41a4061`, the matching proof added 491 modules, comprising 332 in Observables and 159 in FiniteLevel. Including [the fixed-torus reflection positivity theorem](../Lean/Observables/FixedTorusOS.lean), that brought the library to 13,158 proof modules plus the root.

The 85 additional modules now in [Matching](../Lean/Matching/) bring the total to 13,243 plus the root. Their original flat module names are unchanged. [FixedCubeMatching](../Lean/Matching/FixedCubeMatching.lean#L1) imports its parity prerequisite directly to avoid a cycle through the root. The [verification record](continuum/MATCHING-VERIFICATION.md) distinguishes the integrated checks from earlier standalone runs. See [perturbative matching](continuum/MATCHING.md) and the [interacting estimate](continuum/FIELD-MATCHING.md).

The [research notes](INDEX.md) are selected and edited for local navigation. The Python tests and sample data cover finite Wilson conventions, contour geometry and the Gaussian remainder identity.
