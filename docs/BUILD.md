# Building and checking the proofs

## Without Lean

Use Make, Git, and Python 3.9 or later with the standard library. Run commands from the repository root.

```sh
make inventory
make test
make docs
```

The inventory checks [source hashes](../proofs.sha256), case-insensitive module uniqueness, local import closure, acyclicity and reachability from [YMCS.lean](../YMCS.lean). It also screens the proof sources for placeholders and unexpected commands. The screen is a preliminary check. The Lean checks below examine the compiled declarations.

The Python tests exercise finite path, transfer, scaling and reflection conventions. They also compare Gaussian matrix traces with exact conditional integration through a sequence of rectangular maps and test the geometric bounds for omitted labels, including equality at a band endpoint. They give no estimate of the interacting partition function. The documentation check resolves local links, including Lean line references.

## Pinned dependencies

| Dependency | Revision |
| --- | --- |
| [Lean toolchain](../lean-toolchain) | `leanprover/lean4:v4.32.0` at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` |
| [OpenAI-YM](https://github.com/yang-mills-group/OpenAI-YM-20261104) | `c1bb5a5566b2bad9d593980d470439f815895317` |
| Mathlib in its Lake manifest | `81a5d257c8e410db227a6665ed08f64fea08e997` |

The source tree excludes toolchains, external packages and build products. With Lean and Lake installed, run these commands from the YM–CS repository root to prepare a fresh OpenAI-YM checkout alongside it. The parentheses keep your shell in the YM–CS directory.

```sh
git clone https://github.com/yang-mills-group/OpenAI-YM-20261104.git ../OpenAI-YM-20261104
git -C ../OpenAI-YM-20261104 switch --detach c1bb5a5566b2bad9d593980d470439f815895317
YM_DIR="$(cd ../OpenAI-YM-20261104/lean && pwd)"
export YM_DIR
(
  cd "$YM_DIR" &&
  lake exe cache get &&
  lake build YM.Next.FREE_KERNELS.Current YM.Next.FREE_KERNELS.Primal YM.Next.FREE_KERNELS.Traffic
)
```

If you already have a clean, built checkout at the pinned revisions, set `YM_DIR` to the absolute path of its `lean` directory and skip the setup above. The `lean` executable on `PATH` must select the pinned toolchain. Alternatively supply `LEAN` as an absolute path to the binary. Run the checks from the YM–CS repository root.

```sh
make check JOBS=1
make audit
make kernel
```

For repeated use, the ignored file `.local/settings.mk` can contain these two Make assignments with the paths adjusted.

```make
YM_DIR := /path/to/OpenAI-YM-20261104/lean
LEAN := /path/to/lean-4.32.0/bin/lean
```

The [driver](../tools/build.py) uses flat module names and compiles each module in a scratch directory. It supplies its own `LEAN_PATH` containing `.build/objects` and the external Lake library directories. The toolchain version, the two Git revisions, the availability of all direct library imports and possible module name collisions are checked before compiling. External libraries are trusted dependencies. A matching Git revision alone does not verify locally modified sources or the content of external build products.

## Planning a build

Allow about **9 hours for a cold `make check`** or **12 hours for all five Lean checks** on a comparable machine. The [measured run](continuum/MATCHING-VERIFICATION.md#integrated-library) used eight jobs on a 16-core Apple silicon Mac with 128 GiB of RAM. The 13,243 proof modules and the root compiled from source. Long chains of imports limit how many jobs can run at once.

The largest sampled sum of resident memory across build processes was **33.9 GiB** during the exhaustive replay. This figure can count shared pages more than once. Start with fewer jobs on a smaller machine.

The completed `.build` directory occupied **2.5 GiB**. Budget at least 13 GiB free after installing the toolchain and external dependencies, since the driver requires more than 10 GiB free before it starts each compilation. External packages and their build products need additional space and are excluded from these measurements.

## Choosing a check

| Target | Coverage |
| --- | --- |
| `make build` | Compile missing or changed modules and their dependents. Allows work on unpublished source edits. |
| `make check` | Require the source manifest, build incrementally, check the [selected statements and axioms](../Tests/Results.lean), compare [1,360 extension signatures](../Tests/Signatures.lean) against the [recorded digest](../Tests/signatures.sha256), then run LeanChecker on all direct imports of the root and the [additional targets](../Tests/targets.txt). |
| `make refresh` | Also force fresh elaboration of the selected modules and the root, reusing unchanged prerequisites. |
| `make audit` | Check a complete existing build against the manifest and object stamps. Load the root, compare each compiled import list with its source and inspect the transitive axiom dependencies of all safe, total project declarations. |
| `make kernel` | Check the same object inventory, start with only the external imports and submit the local declarations to Lean's kernel in topological batches. |
| `make core-tests` | Build, then execute the 79 original continuum audit scripts and the 79 associated LeanChecker scripts. |
| `make replay` | As for `check`, with separate LeanChecker replay from the declared imports of **every** proof module. Expect a long run. |

Lean runs with two threads per process, a 12,000 MB limit per invocation and warnings treated as errors. `JOBS` controls the number of concurrent processes in the build and the module tests. Start with one. Avoid concurrent builds writing the same output directory. The driver stops starting new elaborations if free space falls below 10 GiB. Allow additional space for objects and logs. Follow the host's resource-monitoring rules on shared machines.

## What the checks establish

The [axiom audit](../tools/AuditLibrary.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. It rejects project axiom declarations. It records every skipped unsafe or partial constant. In this snapshot those records are generated `_unsafe_rec` helpers.

The [kernel driver](../tools/ReplayLibrary.lean) uses `Lean.Environment.replay` on batches of up to 128 modules. Some sibling modules independently generate the same equation theorem. The driver compares name, type, universe parameters and mutual block metadata using Lean's replay compatibility rules. It replays the additional proof under a fresh name. Incompatible duplicates and duplicate non-theorems fail. The driver follows Lean replay's exclusion of unsafe and partial code.

A batch has access to earlier project declarations, including ones outside a given module's own import closure. The separate `LeanChecker.replayFromImports` tests check a module in its own import context. Neither form of replay reruns the source elaborator or verifies the physical interpretation of the statement.

## Fixed-cube comparison

The [85 matching modules](../Lean/Matching/) belong to the [library manifest](../proofs.sha256). The [root](../YMCS.lean) imports [BareRatioCheck](../Lean/Matching/BareRatioCheck.lean), which imports [PhysicalParity](../Lean/Matching/PhysicalParity.lean). All 85 receive individual LeanChecker replay in `make check` and participate in `make audit` and `make kernel`. The older `make matching-example` command remains an alias for `make check`. See the [proof guide](continuum/PARITY-PROOF.md#verification-boundary) and [verification record](continuum/MATCHING-VERIFICATION.md).

`make parity-coefficient` compiles the [Gaussian numerical check](../Tests/Finite/check_parity_coefficient.cpp) with a C++17 compiler and runs the finite Fourier sums and [mesh-limit comparison](continuum/ODD-COEFFICIENT.md). This optional target is separate from `make test`.

## Reproduction and troubleshooting

Logs are in `.build/logs`, including `Results.log`, `Signatures.log`, `AuditLibrary.log` and `ReplayLibrary.log` after the relevant checks. See the [current verification record](continuum/MATCHING-VERIFICATION.md) and the [earlier snapshots](verification.txt). The signature baseline compares Lean's printed output byte for byte, so a formatting change can also trigger review.

The driver keys each local object by its source hash, transitive local dependency keys, toolchain version, library revisions and compiler flags. It checks the object digest before reuse. Retain the stamps with their objects. A build can resume after a failed module. Use a new checkout or a fresh output directory for a full source rebuild. From a shell with `YM_DIR` exported and the correct `lean` on `PATH`, the following uses an independent directory.

```sh
python3 -I tools/build.py check --out .local/cold --jobs 1
python3 -I tools/library.py audit --out .local/cold
python3 -I tools/library.py kernel --out .local/cold
python3 -I tools/build.py build --out .local/cold --core-tests --jobs 1
python3 -I tools/build.py replay --out .local/cold --jobs 1
```

Use a previously unused path for a cold run. Reusing the path permits incremental builds. The direct Python commands read environment variables, while `.local/settings.mk` only affects Make.
