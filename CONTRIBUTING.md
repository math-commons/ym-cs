# Extending the proofs

Start with the [claims report](REPORT.md) and the [build guide](docs/BUILD.md). Use a separate working branch for each question. Keep proposed comparisons with other regulators outside this baseline unless the comparison has its own explicit hypotheses and proof.

## Sources and credit

Include a short source statement in every pull request, including changes to notes, tests, scripts and data. Describe what you added and what you checked. Say “none” when there are no outside sources or no substantive AI assistance. Flag uncertainty explicitly. A single sentence is fine for a small edit.

* **Mathematics.** Credit the source of the statement and the argument separately when they differ. Cite a paper and section, a theorem or a public discussion. If an issue comment supplied the idea, link to it. Say what you proved, extended, corrected or formalized.
* **Implementation.** Distinguish work you wrote independently, a library you import and material you copied, adapted, translated or generated. For reuse, give the source link, revision, path or declaration, changes, license or permission and retained notices. For generated files, identify the generator and inputs. List only dependencies relevant to the change.
* **People and tools.** Give the name or handle and role each contributor wants credited. Describe substantive AI assistance, including the tool or model if known, what it did, what material it transformed and what a person reviewed. Disclose unresolved checks.

The human submitter should confirm authority to submit their own work under [Apache-2.0](LICENSE) and identify the terms covering third-party material. Keep applicable notices and mark modifications. If permission is uncertain, describe the issue without posting the material or private correspondence. Ask a maintainer before including it.

**Before merge**, record who reviewed what and resolve permission questions for the material being included. Preserve agreed credit and sources for substantial changes in the relevant file or [source record](docs/SOURCES.md), with a link to the pull request. One entry can cover a batch with common origins and terms. List exceptions separately. Agree on any change to the project byline with the people concerned.

See the [sample statements and worked source audit](docs/PROVENANCE-EXAMPLE.md). Maintainers handle release audits.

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
