# Final reconciled manuscript and reference audit

Baseline: main 955a0083 (peer PR #310); its checked manuscript has 75 pages. Current canonical TeX combines that peer's coordinates, phase-slice and topology proofs with this campaign's compactness, physical-jet, residual, closeness and local-branch deductions. Read-only review; no compilation or canonical writes by this reviewer.

## Source/prose findings

The operator-index route now avoids the rejected coefficient-class shortcut. Composition uses the corrected gluing derivative's invertibility and a same-map weighted operator comparison. End breaking uses invertibility on ker(lambda)×R, obtains full joint index one, and subtracts the one actual parameter direction to obtain fixed-parameter index zero. The original signed coefficient class and character remain separate. No coefficient class in an enlarged label space is identified with a class in a smaller geometric boundary-label space.

The local-branch continuity proofs preserve the already selected corrections. Composition retains the actual time as branch parameter; end breaking retains it as an unknown of the frozen equation with the original physical phase as external observation. The common late thresholds are chosen using the coordinate-recovery radius and small-value uniqueness tolerance before arbitrary base necks. The separate value-absorption argument is present; uniqueness is not incorrectly inferred from the source-norm quadratic remainder alone.

The old neck-source-gauge continuity proof is now expressly restricted to fixed-continuation gluing; disc gluing retains its own source identifications. It no longer creates a hidden H-family source-continuity premise.

Three compact-family wording corrections were sent to root before compilation:

* The earlier local equation-passage paragraph's statement that every window escaping both transition centres has the exact autonomous equation must be scoped. In a bounded compact middle region the relative perturbation only tends to zero; its coefficient convergence and the original equation-passage theorem give the same limit.
* The level-matching paragraph's initial exact-gap assertion needs the same compact-middle qualification. The later converse-gluing paragraph already states this exception correctly.
* The composition preglue's zero-Hamiltonian/identity-flow statement applies to the moving-cylinder case. The compact fixed-boundary comparisons use full chord-flow coordinates at their possibly nonconstant Hamiltonian chord. Their physical exterior formulas and splice-value bound are unchanged.

Those three corrections are present in the compiled final TeX (visible on pages 34–35 and 37). The unused phase dual-norm continuity/source-gauge sentence has now been removed. The end-breaking finite-energy paragraph explicitly scopes the fixed J_A estimate to the moving family and states the actual varying-structure compact-middle/tail estimate for fixed-boundary comparisons. The revised pages 40–41 have been rendered and inspected again and are clean.

## Reference review method

`reindex_review.py` is portable and read-only with respect to the repository. It loads only sha/norm/labels/matches/choose definitions from the existing 6309 build helper using AST selection; it never executes that module's top-level baseline rebuild or canonical writes. The local runtime lacks PyMuPDF, so extraction uses the available pypdf backend for **both** old and new PDFs with the same NFKD/alphanumeric normalization and header handling. Rendering uses the established ImageMagick PDF tool; page-bound text is independently checked with pdfplumber. No package installation was needed.

The old TeX/PDF bytes are fetched exactly by `git show 955a0083:<path>` and checked against the baseline mathematical-reference hashes. The 6309 compiled-label manifest is bound to the same TeX/PDF through its build-provenance hashes. No old manuscript rebuild is necessary. It checks all 88 old searches in their old page ranges, then locates their new counterparts using actual compiled-label displacement and the existing ambiguity gate. It preserves any previously included statement label inside a range when the matching phrase and label move to different pages.

All 79 source labels remain present before compilation; no new label is introduced. Compiled numbering and preservation, all 88 old/new searches, external-source/reference equality, bibliography keys, unchanged margin-selection preamble, unresolved-reference errors, overfull boxes and page-bound text are checked when the final PDF/AUX/log become available. Output is written only under the explicitly supplied temporary review directory.

## Phrase/context patches

The 88 mathematical-reference search phrases remain mathematically appropriate in the current TeX; no shorter substitute search is proposed in advance of the actual PDF check. The preview-only old heading `Choice and continuity of the frames` must become `Choice of the frames`; this was never one of the 88 canonical reading searches, so it requires no mathematical-reference patch. The manuscript's `classwise`→`in each relative class` edits do not affect any canonical search phrase. Formalization-specific blueprint contexts using `classwise endpoint predicate` or `classwise marked quotient` remain technically precise and need no prose-motivated rewrite.

## Completed build, reindex and visual results

**PASS for the reconciled manuscript/references at the hashes below.** The root's final single-worker build has 81 pages, compared with 75 at the exact peer baseline. No compilation or canonical PDF/reference write was performed by this reviewer.

* TeX SHA256: `882dcfa7faefe2ee319345896e46d9a380f9d1e8b4ebfaf018d551ab5209497c`.
* PDF SHA256: `c89619cb2e57445e8b1baa181613c1a3d97343f719abed29cf8e1927e43b58eb`.
* All 79 compiled labels preserved; no numbering changes.
* All 88 baseline searches matched inside their old ranges and all 88 revised searches matched and were reindexed by the existing label-displacement rule. No phrase or context patch was needed.
* All external sources and references unchanged; all bibliography keys unchanged; all 635 current active-node bindings preserved.
* No unresolved references/citations/errors, no overfull boxes and no text characters outside any page.
* All 94 external URI link annotations remain, with the same 26 targets and exactly the same multiplicities as baseline.
* Rendered and inspected title/abstract page 1 and every page in the changed proof regions 15–23 and 32–45. Equations, paragraphs and page breaks are readable, and no collision, cropped line or margin overflow was found. Margin references visible on the title/introduction page remain separated from body text.

Outputs: `review.json`, `reference-reindex-review.json`, `compiled-labels.json`, `proposed-reference-patches.json` (empty patches), `proposed-math-references.json`, `link-comparison.json`, `preview-page-*.png` and the portable script. Root should copy/apply proposed references only while the canonical TeX/PDF still have these hashes; any source change requires a fresh build/reindex.

## Citation-auditor applicability limitation

The established citation/margin preamble is **byte-for-byte identical** to baseline. This manuscript deliberately defers selectable margin text to the end of each page stream and uses separate body citation markers. It does not use the different locked-margin Watermark appearance mechanism expected by the skill's standard annotation audit.

The standard `audit_margin_pdfs.py` returns exit 1 for the exact baseline as well: `75 pages, 0 margin appearances`, `no selection-safe margin notes`. Root reports the same unsupported-mechanism result for the new PDF. This is an applicability limitation of that locked-annotation checker, **not a passed standard locked-margin audit** and not evidence that the actual established selectable-margin mechanism regressed. `baseline-standard-margin-audit.json` records the baseline result. Root's separate native PDFKit test on both the exact baseline and the preceding revised PDF passed: 52 working margin links, 41 body selections beside notes, every page copyable (75 baseline / 81 revised), zero errors. This verifies the actual selectable-margin mechanism, not the inapplicable locked-annotation mechanism. This reviewer does not relabel that prior-revision receipt as a rerun on the two final prose edits; the established preamble remains byte-identical and the current 94 URI annotation targets/multiplicities match baseline exactly. Do not replace the user's established citation behavior to satisfy a checker for another mechanism.
