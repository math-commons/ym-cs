# Extending the proofs

Start with the [claims report](REPORT.md) and the [build guide](docs/BUILD.md). Use a separate working branch for each question. Keep proposed comparisons with other regulators outside this baseline unless the comparison has its own explicit hypotheses and proof.

## Changing the library

1. Choose a unique module name, including on a case-insensitive filesystem. Place the file in the relevant subdirectory of [Lean](Lean/). Use one `import Name` per line, with the original flat module names.
2. Check that [YMCS.lean](YMCS.lean) reaches the module. A new terminal theorem file needs an import there. A prerequisite of an existing module is already included. Keep distinct declarations in distinct namespaces.
3. Make hypotheses explicit. For a new main theorem, put `#print axioms` in its file, add its fully qualified name to [Results](Tests/Results.lean) and update [the report](REPORT.md). If it is not a direct import of the root, it can be selected for isolated replay in [targets.txt](Tests/targets.txt).
4. Run `make build` during development. After reviewing the changed sources, run `make snapshot` and inspect `git diff -- proofs.sha256`. This updates the list of Lean files under `Lean` and `Tests` plus the root. It confers no verification by itself.
5. Run `make check`, `make audit`, `make kernel`, `make test` and `make docs` before accepting a new baseline. For changes to the original continuum arguments, also run `make core-tests`. Record the exact coverage, any cache reuse, and any hypotheses that remain open.

The extension signature check is intentionally strict. If a statement changes, compare the old and new `.build/logs/Signatures.log` on the pinned toolchain, review the mathematical consequences, and update [the digest](Tests/signatures.sha256) only for an intentional change. Keep local logs, object stores, absolute paths, credentials and machine settings out of Git.

## Reviewing a claim

Check the theorem's quantifier order, scale dependence, normalization and limiting procedure. For clovers, distinguish a fixed spatial base from a uniform bound on growing boxes. For Wilson pairs, specify the allowed side lengths, smearing, normalization and subsequence. A derivation in a research note should remain labelled as a paper argument until its claimed application is checked in Lean.

## Checking mathematics in Markdown

Run `make docs` to check local links, then preview the changed equations on GitHub. For display equations with TeX escapes, use a fenced `math` block outside lists. For inline math that contains Markdown punctuation, enclose the TeX in backticks inside the dollar signs. Keep formulas outside link labels so that GitHub renders them. Check norms, braces, subscripts and row breaks against the source.
