# Verification of the continuum parity theorem

## Integrated library

The [Matching directory](../../Lean/Matching/) contains all 85 modules of the fixed-cube comparison. [YMCS](../../YMCS.lean) now imports [BareRatioCheck](../../Lean/Matching/BareRatioCheck.lean) and thereby [PhysicalParity](../../Lean/Matching/PhysicalParity.lean). The [manifest](../../proofs.sha256) covers the 13,243 proof modules, the root and 160 test files. See the [build guide](../BUILD.md) for the pinned toolchain and reproduction instructions.

**All five Lean targets passed on 1 January 2027.** The run used the proof sources in `41168595ce11081dcba3e02c24a2f7ba5d25f30c`. It began with zero cached YM–CS objects. The [pinned Lean 4.32.0 toolchain and external libraries](../BUILD.md#pinned-dependencies), including OpenAI-YM and Mathlib, were already installed and built. This was a cold project build on one machine. Independent reproduction on a second machine remains open.

| Command in run order | Wall time | What passed |
| --- | ---: | --- |
| `make check JOBS=8` | 9 h 05 m 14 s | 13,244 fresh compilations including the root, 892 named axiom reports, 1,360 matching signatures and 1,302 selected LeanChecker replays, including all 85 matching modules |
| `make audit` | 17 s | 119,324 constant records, including 87,447 theorem records, across all 13,244 modules |
| `make kernel` | 7 m 35 s | Batch kernel replay of the same 119,324 records, including 75 repeated theorem records checked under fresh names |
| `make core-tests JOBS=8` | 2 m 16 s | All 158 original continuum scripts, including 4,255 axiom reports |
| `make replay JOBS=8` | 2 h 42 m 52 s | All 13,243 proof modules replayed from their own imports, with the named axiom and signature checks repeated |

The [audit](../../tools/AuditLibrary.lean) permitted only `propext`, `Classical.choice` and `Quot.sound`. The audit and batch replay excluded 208 generated `_unsafe_rec` helpers, all reported as `partial=true` and `unsafe=false`. The [five new named checks](../../Tests/Results.lean), including [`physical_signature`](../../Lean/Matching/PhysicalParity.lean#L27) and [`bare_ratio_check`](../../Lean/Matching/BareRatioCheck.lean#L18), each reported exactly the three permitted axioms.

To reproduce the run, prepare the [build environment](../BUILD.md#pinned-dependencies), start with an empty project object directory and run the commands in the table in order. The last four commands reuse the objects from the first. On a 16-core arm64 Mac with 128 GiB of RAM the sequence took 11 h 58 m, with 2.5 GiB in `.build` at completion. The SHA-256 digest of `proofs.sha256` was `7f0c29dd424efa42f1ea62198cf9e9e13d22b017ef026adc9738ab3544b33b72`.

The inventory, local documentation links, 57 finite regression tests, both geometry checks, five Gaussian-tail tests and [numerical coefficient check](ODD-COEFFICIENT.md) also passed.

## Combined tree

This section records the earlier run **before** moving the matching modules into the library. Its commands and manifest digests refer to that revision.

**All four Lean checks passed on 31 December 2026** at [`1fe2be4`](https://github.com/math-commons/ym-cs/tree/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c). This revision combines the parity work with the [fixed-torus reflection positivity theorem](../../Lean/Observables/FixedTorusOS.lean) from [PR #2](https://github.com/math-commons/ym-cs/pull/2). The [root](../../YMCS.lean) imports `FixedTorusOS`, and [the result checks](../../Tests/Results.lean) include `correlation_os`.

| Target | Coverage of the combined tree |
| --- | --- |
| `make check` | 13,158 proof modules plus the root. All 887 named axiom reports passed, all 1,360 extension signatures matched and LeanChecker replayed 1,217 selected modules from their imports. |
| `make audit` | The audit checked 117,867 constant records, including 86,288 theorem records. Only `propext`, `Classical.choice` and `Quot.sound` were permitted. |
| `make kernel` | The kernel replayed 13,159 modules in batches, starting from the external imports. The 117,867 records include 74 repeated theorem records replayed under fresh names. |
| `make matching-example` | The [driver](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/tools/matching.py) compiled all 85 standalone modules from source in a fresh temporary directory, verified 196 named axiom reports and replayed each module from its own imports. |

**Scope.** Both library checks excluded 204 generated `_unsafe_rec` helpers. The audit identified every one as partial with `unsafe=false`. At that revision the 85 standalone modules were outside the root, library audit and batch kernel replay. The fourth target covered them separately. In particular, [`fixed_cube_coefficient`](../../Lean/Matching/ContinuumSignature.lean#L47), [`physical_signature`](../../Lean/Matching/PhysicalParity.lean#L27) and [`bare_ratio_check`](../../Lean/Matching/BareRatioCheck.lean#L18) each replayed successfully and reported only the three axioms above.

### Reproducing the combined run at `1fe2be4`

The run used Lean 4.32.0 on arm64 macOS with the [pinned dependencies](../BUILD.md#pinned-dependencies). It took about 86 minutes with six build jobs. The build driver validated and reused 12,413 objects from an earlier local checkout and compiled 746 modules, including the root. **Independent reproduction from a clean checkout on a second machine remains outstanding.**

On [that revision](https://github.com/math-commons/ym-cs/tree/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c), follow its [build guide](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/docs/BUILD.md) and run these commands from the project root. For a cold project build start with no YM–CS objects. Adjust `JOBS` to the available memory.

```sh
make inventory
shasum -a 256 -c docs/continuum/matching.sha256
make JOBS=6 check audit kernel matching-example
```

The [library manifest](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/proofs.sha256) covered all 13,319 Lean sources in the library, root and tests. The [matching manifest](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/docs/continuum/matching.sha256) covers all 85 standalone sources, both drivers and the toolchain pin. All entries matched. Their SHA-256 digests at the tested revision are

```text
6fa837127ab12fc36eaeae8f4b482dbbd0df53531a3149b7fa391c1af3f73078  proofs.sha256
a56ff263c15f54bd9abd41ed740ba92291d39cdae98ef2aac1e437daa3138c0c  docs/continuum/matching.sha256
```

For individual replay of **every** library proof module in a single run, use `make replay`. The combined run used the selection in `make check` and the full batch replay in `make kernel`.

## Earlier development snapshots

The remaining sections describe the parity work before integration with PR #2. The short revision IDs identify development snapshots. Their counts are historical and overlap with the combined run above. The [earlier verification record](../verification.txt) also covers the separate reflection positivity change.

Local checks on 31 December 2026 for `proof/parity-common-source`. Library revision `90da1e2` descends from `41a4061`. The [build guide](../BUILD.md) pins Lean 4.32.0, OpenAI-YM and Mathlib. The [first release and handoff records](../verification.txt) have their own counts.

### Library

The SHA-256 digest of [proofs.sha256](../../proofs.sha256) is `f6848170b30943c7fa5e2b160d320ca525e5a544248a3930ac8b8c97a556a8d3`.

| Check | Result |
| --- | --- |
| Inventory | 13,157 proof modules, one root, 160 Lean checks, 255 direct library imports |
| Build | Passed incrementally. Reused 13,145 objects and compiled all 12 new proof modules and the root with warnings treated as errors. |
| Whole-library audit | Passed for 117,866 constant records, including 86,287 theorem records. Only `propext`, `Classical.choice` and `Quot.sound` were found. |
| Whole-library kernel replay | Passed for all 13,158 modules, including the root. Replayed 74 repeated theorem records under fresh names. |
| Exclusions | Both library checks excluded 204 generated partial recursion helpers. The audit log identified each as `_unsafe_rec`, with partial true and unsafe false. |
| Statements and signatures | All 886 [named axiom reports](../../Tests/Results.lean) passed and all 1,360 [extension signatures](../../Tests/Signatures.lean) matched the pinned digest. |

The incremental build reused the prior library objects. All 13,145 previous proof modules retained their complete fingerprints and object digests. The only changed existing object was the root. For the parity proof we verified all 13,158 cached objects and repeated `make audit kernel` with the same audit and kernel counts. The library sources and manifest are unchanged from `90da1e2` to `adfd493`. No cold rebuild of the library was performed.

### Individual LeanChecker coverage

For each local proof module, we checked for a successful replay from its imports with identical final source and dependency fingerprints and identical compiled object digests. The comparison also required every transitive local import to match. Only the first qualifying replay for each module contributes to the last column.

| Run | Individual replays | Matching final dependency closure | Newly covered |
| --- | ---: | ---: | ---: |
| Full replay at the earlier frozen snapshot `f71ca09` | 12,724 | 12,453 | 12,453 |
| Standard `make check` at `802c89d` | 1,164 | 1,164 | 652 |
| Check selecting the 24 ParityField modules at `b786fca` | 24 | 24 | 24 |
| Check selecting the 16 ParityTail modules at `581ff8c` | 16 | 16 | 16 |
| Check selecting the 12 ParityScalar modules at `90da1e2` | 12 | 12 | 12 |
| **Union** | | | **13,157** |

The last run used a temporary copy of the check driver with its replay selection limited to the new modules. It ran the full named and signature checks. No single individual replay run covered the entire final tree. Use `make replay` to reproduce that coverage in one run. The root was built and included in batch kernel replay.

### Standalone matching modules

The [continuum theorem](../../Lean/Matching/PhysicalParity.lean) and the [level-one integral](../../Lean/Matching/BareRatioCheck.lean) are at proof revision `adfd493747b7aece5553ca3f7f14d73156d8313c`. In these runs the 85 files were checked separately from the library inventory, root and batch audit. The earlier run at `6b60627` covered only seven modules and 39 named reports. The [paper proof](PARITY-PROOF.md#verification-boundary) and [source audit](PARITY-AUDIT.md) identify the later results that discharge the hypotheses of that reduction.

| Step, in [driver order](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/tools/matching.py) | First and last module | Files | Axiom reports |
| --- | --- | ---: | ---: |
| Signed input and the reduction to Gaussian estimates | [FixedCubeMatching](../../Lean/Matching/FixedCubeMatching.lean) through [PathInputs](../../Lean/Matching/PathInputs.lean) | 8 | 41 |
| Gaussian integrals and microscopic matrices | [WickGram](../../Lean/Matching/WickGram.lean) through [BareHistory](../../Lean/Matching/BareHistory.lean) | 15 | 48 |
| Spatial estimates along the actual histories | [PeriodicShell](../../Lean/Matching/PeriodicShell.lean) through [SpatialSignature](../../Lean/Matching/SpatialSignature.lean) | 14 | 31 |
| Curl inversion, Wilson kernel and strict signs | [CurlSection](../../Lean/Matching/CurlSection.lean) through [ContinuumParity](../../Lean/Matching/ContinuumParity.lean) | 21 | 38 |
| Wilson slope | [ScaleJacobian](../../Lean/Matching/ScaleJacobian.lean) through [WilsonSlopeValue](../../Lean/Matching/WilsonSlopeValue.lean) | 11 | 14 |
| Two centered lines and continuum limit | [FoldFrequencies](../../Lean/Matching/FoldFrequencies.lean) through [PhysicalParity](../../Lean/Matching/PhysicalParity.lean) | 15 | 23 |
| Level-one determinant ratio | [BareRatioCheck](../../Lean/Matching/BareRatioCheck.lean) | 1 | 1 |
| **Total** | | **85** | **196** |

#### Reproducing the proof checks

On the pre-integration revision, the [source manifest](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/docs/continuum/matching.sha256) includes all 85 standalone modules, both Python drivers and the pinned toolchain. Its SHA-256 digest is `a56ff263c15f54bd9abd41ed740ba92291d39cdae98ef2aac1e437daa3138c0c`. From the project root, in the [build environment](../BUILD.md), run

```sh
shasum -a 256 -c docs/continuum/matching.sha256
make matching-example
```

At that revision the driver checks that its module list equals the set of standalone files and that no name shadows a library object. It compiles the files from source in an empty temporary object directory with warnings treated as errors. [The axiom checker](../../tools/build.py) matches every printed name to its source request in order, rejects unexpected axioms and requires at least one report per file. Each standalone module is then replayed separately with `LeanChecker.replayFromImports`. The driver checks that all source hashes are unchanged when it finishes.

#### Recorded compilation and replay results

Both runs finished with exit status zero. In each case the names and order of all replay records matched the source list, and every individual replay log contained its expected success line.

| Proof revision | Entry point | Fresh standalone builds | Replays passed | Named reports passed |
| --- | --- | ---: | ---: | ---: |
| `8e2818f` | `make matching-example` through [PhysicalParity](../../Lean/Matching/PhysicalParity.lean) | 84 | 84 | 195 |
| `adfd493` | [Matching driver](https://github.com/math-commons/ym-cs/blob/1fe2be4294d99a9ed2d5ab06462ba667cb727e4c/tools/matching.py) in an isolated archive, through [BareRatioCheck](../../Lean/Matching/BareRatioCheck.lean) | 85 | 85 | 196 |

These runs overlap. The second includes the entire first set and the extra bare integral theorem. Both used the same verified library objects. The driver’s final line for the second run was `PASS matching: 85 modules, 196 named axiom reports`.

The `adfd493` run compiled all 85 files from an isolated copy of the committed sources against the checked library. All 196 reports give distinct fully qualified names, and every report lists exactly the same three axioms. The logs of all 84 modules shared with the earlier `8e2818f` run agree byte for byte. The two final reports are

```text
'YMCS.Torus.ParityClover.physical_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'YMCS.Torus.ParityClover.bare_ratio_check' depends on axioms: [propext, Classical.choice, Quot.sound]
```

During development, a temporary file named `InverseEntries` collided with a library module. That trial was stopped and excluded. The implementation is now [DiracEntryDecay](../../Lean/Matching/DiracEntryDecay.lean). The final runs check the names before compiling and use no scratch objects.

### Finite checks

At `34089e2`, `make test` passed all 57 earlier Python tests, geometry checks for 5,192 oriented words and 53,517 strip placements, and all five [Gaussian tests](../../Tests/Finite/check_gaussian_tail.py). This revision adds one regression to the tests at `adfd493`. All Lean files and their build drivers are unchanged.

* The matrix recursion agrees with independent sums over triangle labels for 291 window choices across three integer matrix families. A second construction isolates all 343 ordered assignments of three edge labels on seven scales, each with 13 choices of windows, for 4,459 additional cases. It checks the contribution of an old real pair separately.
* The shifted exponents in the [geometric sum](PARITY-PROOF.md#which-triples-occur-and-how-to-sum-them) are checked for all nonempty admissible bands, history lengths and ordered triples with $1\le m\le11$. Of 1,476,755 combinations, 1,352,717 contribute to the remainder. For 365 of them the exponent equals $\min(b,n,r)>0$. A strict inequality would fail.
* Direct conditional quadrature against a standard normal uses seven nodes with exact moments through degree seven. Products in the recursion have degree at most six in each fresh noise. The test evaluates all seven entries in changing dimensions with rectangular lifts, checks the two mixed attachments separately and compares all four remainder terms with scaled matrix traces for 138 window choices across three examples. Arithmetic is exact. The examples use synthetic maps.

`make parity-coefficient` passed the [finite Gaussian checks](ODD-COEFFICIENT.md#reproducing-the-finite-calculation). On the $8^3$ and $16^3$ grids the fast sum agreed with the direct Wilson numerator at every momentum to within $4\times 10^{-15}$. The 15 finite pairs through $256^3$ passed the sign and Green function checks. Five mesh-limit sums passed the cutoff comparisons. These checks use floating-point arithmetic.
