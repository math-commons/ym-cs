# Crediting a contribution and checking its sources

## What to write in a pull request

Use the [contribution guide](../CONTRIBUTING.md#sources-and-credit). These examples illustrate the level of detail. Replace bracketed text with the actual references and give only confirmations you can make yourself.

**Small correction**

> I fixed a broken link and ran `make docs`, with no outside sources or AI assistance.

**New formalization of a known argument**

> I formalized the bound in [paper, section and equation] using the proof in [source, lemma]. My contribution is the Lean proof and an explicit dependence on the volume. I wrote the code independently using [Mathlib lemma]. No external code was copied. [Model] suggested tactics for the final inequality. I reviewed the proof and ran [checks]. Uniformity in the cutoff remains open. Please credit [handle] for the formalization and [name] for the volume estimate.

**Port of existing code**

> I adapted [project, commit, file and declaration] by [upstream authors] for a three-dimensional lattice in [destination file]. I changed the index type and normalization. The source is covered by [license or grant at that revision]. I retained [notices] and marked my changes in [file]. No AI assistance. I ran [checks]. Please credit [handle] for the port.

## A worked audit of YM–CS

This example covers the Git source tree at [ebb1462](https://github.com/math-commons/ym-cs/tree/ebb1462b40c7b93972b9aa83b4efe8d8757b6583). It illustrates what maintainers can check at release time. A contributor only needs to account for the material they introduce.

**Mathematical credit.** The [acknowledgments](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/README.md#acknowledgments) and [citation file](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/CITATION.cff) describe the roles of OpenAI Astra, Claude Fable and Michael R. Douglas. Edward Witten suggested the problem. The ultraviolet argument draws on Bałaban and the OpenAI Yang–Mills construction. Cite the relevant source even when writing a new proof independently.

**A dependency.** [FaceRows4](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Kernels/FaceRows4.lean#L1-L3) imports `Current`, `Traffic` and `Primal` from OpenAI-YM. [Projection](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Kernels/Projection.lean#L1) also imports `Traffic`. These four lines use three separately installed modules. The [notice](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/NOTICE) identifies the revision and upstream attribution. A port of a proof body would need a separate record of the source, changes and terms.

**A batch of proofs.** [PR 20](https://github.com/math-commons/ym-cs/pull/20) added 85 modules under `Lean/Matching/`. The [verification report](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/docs/continuum/MATCHING-VERIFICATION.md) identifies the source used for the build. The manifest and Lean proof files at the merge agree with that revision. This establishes which files were integrated. Use a contributor statement to document who developed the argument, who formalized it and who reviewed it.

### Repeat the public checks

From the root of a clean checkout at the revision above, with Git history available, run

```sh
git rev-parse HEAD
make inventory
git ls-files '*.lean' | wc -l
git ls-files 'tools/*.lean'
git grep '^import YM\.' -- Lean/
git diff --diff-filter=A --name-only HEAD^1 HEAD -- Lean/Matching/ | wc -l
git diff --exit-code 41168595ce11081dcba3e02c24a2f7ba5d25f30c HEAD -- proofs.sha256 Lean/ Tests/ YMCS.lean
```

The [inventory check](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/tools/build.py#L36-L66) matched all 13,404 manifest entries against the files, covering 13,243 proof modules, one root and 160 Lean checks. The 13,406 tracked Lean files also include two verification tools outside the manifest. The final two commands give 85 additions and an empty diff respectively. This audit did not rerun Lean.

### What needs other evidence

An earlier comparison found byte-identical research copies for 12,014 of the 13,243 proof modules. The remaining 1,229 were traced to changes in Git. The [historical inventory fingerprints](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/docs/SOURCES.md#historical-inventory-fingerprints) are public. Repeating that comparison requires the earlier source copies.

Neither a matching hash nor a Git author field establishes permission or personal responsibility. For each assembled batch, the maintainer should record the basis for redistribution, the human reviewer and scope, and any outstanding questions about tools or third-party inputs. Keep private evidence separate. A missing record leaves a question open.
