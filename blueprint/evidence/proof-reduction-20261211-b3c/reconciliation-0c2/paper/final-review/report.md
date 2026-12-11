# Final bubble-reconciled paper and references: PASS

Baseline: main `0c258c123bd967353161a9765d81e59d5897c792` (including PR #314). Root built and installed the final merged paper after the guarded 633-node migration. This reviewer performed only read-only reindexing, source/metadata comparisons and PDF inspection; no canonical edits, builds, Git mutations or routing.

## Exact artifact

* TeX SHA256: `538efd249e01166b0ffd8e8d8cc89e719c2b63ed826644c2969b8f802b5385e7`.
* PDF SHA256: `d029615263dec153f0fb235179f2e044aa00d282b3ee0ca383401ac6ee8ac32a`.
* Revised PDF: 85 pages; exact peer baseline PDF: 79 pages.
* Canonical TeX/PDF bytes match the source/build hashes above.

## Reindex, labels and bibliography

All 79 compiled labels remain with unchanged numbering. Every one of the 88 original reading searches matches within its old range; all 88 revised searches match at the expected compiled-label displacement. Updated ranges retain their included statement/equation labels when necessary.

All 633 active-node reference bindings are preserved. The retired bubble-extraction action is not reintroduced. No search phrase/context patch, reference key or external source/reference metadata change was needed.

The ordered bibliography equals the current peer baseline exactly. All older keys retain their original relative order, and FZ15 is between FHS95 and GKMRR25, as accepted in PR #314. Its DOI is present and linked. `bibliography-order.json` records the ordered keys.

The final TeX log contains no unresolved citations/references, errors or overfull boxes. Independent pdfplumber geometry inspection found no character outside any of the 85 pages.

## Links and margin behavior

Both peer baseline and revised PDFs have **96 URI annotations**, with exactly the same **27 target URLs and multiplicities**, including the new FZ15 DOI. Every current URI link rectangle is ordered and inside its page. The two wrapped FZ15 title lines retain their link rectangles without clipping. These are static annotation/geometry checks, not native click testing.

The full citation/margin preamble remains byte-identical to the peer and earlier reviewed editions. It deliberately uses deferred selectable page-stream margin notes. The standard locked-margin annotation checker exits 1 on the exact peer baseline too (`79 pages, 0 margin appearances`), so that checker is inapplicable to this established mechanism; no locked-margin pass is claimed.

Native PDFKit probes are owned separately by root. Their scope is rectangular body-region selections beside margin notes and link hit targets, not full-body-copy isolation. This report does not assign an earlier probe receipt to this new 85-page artifact. The present checks establish preserved mechanism, static link targets/bounds, clean rendered pages and successful text extraction from every current page.

## Mathematical and visual review

The new bubble paragraph explicitly applies the graph construction and parameter/offset classification to an arbitrary bounded-energy concentrating sequence. It assumes neither a finite concentration set nor convergence away from the point, and it does not use the earlier small-energy derivative bound at a concentration point.

The normalization retains a nonzero graph derivative; constant auxiliary/source projections and the same gauge readback recover a nonconstant physical bubble for the original frozen limit datum. The finite-area argument uses the original density, the actual compact target and fibrewise symplectic shear. The lower and upper physical Lagrangian labels remain the original frozen labels. Energy/class accounting and index exclusion remain separate. FZ15's precise removal statement is cited in the preservation report; no blanket replacement of the compactification theorem is made.

Rendered and inspected every page **36–50**, covering the new bubble proof and removal formula, adjacent level matching, low-index classification, shifted actual-operator comparison, explicit preglue, composition branch, end phase/index/branch, closeness and exact-tail topology. Also inspected bibliography page **84**, where FZ15 appears. All prose, equations, links and page breaks are readable and free of collision or clipping.

The first 35 pages have exactly the same text and glyph geometry, character by character, as the preceding reviewed 83-page edition. Thus earlier complete inspections of the title/margins, proof region 15–23 and weight/local-passage region 32–35 remain applicable. `prefix-geometry-comparison.json` records this identity. All 85 pages additionally passed the page-bound character check.

## Deliverables and reproducibility

`proposed-math-references.json` is ready for root to apply at the exact hashes above; `proposed-reference-patches.json` has empty phrase/context patches. `review.json`, `reference-reindex-review.json`, `compiled-labels.json`, the bibliography/link/prefix checks and preview PNGs contain the detailed results.

The exact used `reindex_review.py` is copied into this output directory, SHA256 `3e611f8c0aee4d2187c96975f1e62ce738fd012726b5a57ec460c942de81454c`. It reuses the unchanged 6309 normalization/label/matching helpers without executing their build/write code, loads exact peer PDF/TeX and bubble compiled-label/provenance manifests by `git show`, and never rebuilds the baseline. Both editions use pypdf with identical normalization/header handling; page geometry is independently checked with pdfplumber. All reviewer output is confined to this temporary directory.
