# Scope and source provenance

This is a local snapshot of the YM–CS construction through the clover, Wilson and spatial separation work of 29 December 2026. It is independent of the later comparison with a different regulator. All local proof modules are ordinary files in this tree. The working directories used during research are unnecessary to build it. External Lean libraries are listed in the [build guide](BUILD.md).

The [source inventory](../proofs.sha256) identifies the Lean proof and test files by their bytes in this repository. Module names were kept flat. The inherited Lean sources retain their original whitespace to preserve their hashes. There are some historical trailing spaces and extra final blank lines. The new directory structure groups them by subject.

| Source group | What was included |
| --- | --- |
| Original continuum inventory | 5,426 files, comprising 5,268 proof modules and 158 audit and replay scripts. The 38 kernel adapters are part of this dependency graph. |
| Supporting regulator modules | 11 additional sources pinned by the continuum checker |
| Observable development | 2,093 modules including the fixed-torus construction, cylinder, pressure and conditional plane theory |
| Finite-level development | All 4,052 proof modules in its frozen proof list |
| Inherited extensions | 266 clover, 311 Wilson and 11 separation modules |
| Wilson work in this repository | 44 additional separation modules and 209 signal modules covering sharp offsets, the trial estimate, Fourier modes and the thermal measures |
| Auxiliary checks | Two review modules for the lag and shell arguments |
| Assembly | [Root import](../YMCS.lean), [selected statements](../Tests/Results.lean), [extension signatures](../Tests/Signatures.lean), build drivers and documentation |

The current tree contains 12,267 proof modules, one root and 160 Lean test files. The first local assembly contained 12,014 proof modules. The 253 new Wilson modules are included in [the isolated replay list](../Tests/targets.txt). The check drivers under [tools](../tools/) run separately from the mathematical library.

## Historical inventory fingerprints

These SHA-256 digests identify the source manifests used during assembly. The historical manifests and their unrelated artifacts are outside the repository.

| Inventory | Digest |
| --- | --- |
| Continuum sources | `b58b670ffdbd2c37a978921b2d70ce8214f0082f30f159437fe5ed827042b464` |
| Finite-level results | `b5dafca988d48bf2d9d41f434a8d04bb2a3383edf45289bbbffdd3cba5edfd9e` |
| Clover, Wilson and separation results | `8e219e83a6d045333bad85d078c5da745885fc55c070fda89711eb1f23ff293a` |

The original continuum source hashes and support pins were checked. The observable files matched the source copies retained with their objects. All imported finite-level proofs matched the frozen manifest. One later change to the original finite-level README was excluded, and this repository has its own overview. The three inherited extension lists matched their results manifest. Their 1,360 printed signatures also agree byte for byte with the concatenated earlier clean-run signature records.

The [research notes](INDEX.md) are selected and edited for local navigation. The Python tests and sample data cover finite Wilson conventions and contour geometry. Machine-specific settings, build logs, cached objects, private review exchanges, ongoing work outside the frozen proof lists and the regulator comparison have been excluded from Git. This assembly makes no licensing or publication decision.
