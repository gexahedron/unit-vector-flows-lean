# Final reconciled paper and references: PASS

Baseline: main `52a746cbe2a533a1d96a929e53d2f4c67a8ec024`, including peer PRs #311/#312. Revised source combines the semantic merge reviewed in `/private/tmp/paper-reconcile-52a-b3c/report.md` with the guarded 634-node proof graph. This reviewer performed no compilation, canonical write or Git mutation.

## Exact reviewed artifact

* TeX SHA256: `87441e11d087f987f5d30b7b25a97c9823fc4f9648e03e0d284a648826898b5e`.
* PDF SHA256: `e2180786f3ee21bf1bd8d57d692e9a24e254603d654af49ec2454b75100a6822`.
* Revised PDF: 83 pages; exact peer baseline PDF: 78 pages.
* Canonical source and PDF match these reviewed source/build hashes.

## Reference and structural checks

All 79 compiled labels remain, with unchanged numbering. All 88 original reading searches match inside their baseline page ranges, and all 88 revised searches match at the expected compiled-label displacement. Updated ranges retain the original included statement/equation label where it separates from the matched phrase.

No reference key, search phrase, context patch or bibliography key was needed. All external source/reference metadata is unchanged. The proposed full reference file preserves all 634 current active-node bindings; neither retired composition preglue nor retired parameter equation-passage is restored. The latter is the peer's additional metadata cut relative to our 3326 branch.

The final TeX log has no unresolved citations/references, errors or overfull boxes. Independent pdfplumber inspection found no character outside any of the 83 pages. Both peer and revised PDFs have 94 URI link annotations, with exactly the same 26 targets and multiplicities.

`proposed-math-references.json` is ready for root to apply. `proposed-reference-patches.json` has empty phrase/context patches. This proposal is bound to the exact hashes above; another source/PDF change requires a fresh build and reindex.

## Mathematical and prose preservation

The peer's initial `0<delta<1` cap, its precise weighted relative-scale decay estimate, full shifted-data regime classification, constant auxiliary-parameter graph, fixed real-axis product boundary Lagrangians, compact tame form, physical readback, every-value-limit derivative argument, and explicit buffered-band composition preglue are retained. The selection order is explicit: all threshold and weight caps are initial choices, not reselections after extraction or datum selection.

The merged passage also retains our graph-energy comparison and both small-energy margins. It distinguishes the compact bounded-middle region, where the actual relative perturbation only tends to zero, from the exact moving/exterior windows. The preglue retains chord-flow coordinates for compact comparisons with nonzero Hamiltonian and full nonconstant chords. No selected comparison is silently replaced by its limit.

All our same-map operator-index, nonzero-offset, native-equation, local branch, frozen-phase, full-class, physical-jet, whole-square closeness and exact-tail topology arguments remain. In particular index zero of a recovered strip comes from its actual corrected derivative and one-map coordinate comparison; it is not inferred from an enlarged coefficient class. The end-breaking parameter remains an actual unknown, with the original phase fixing only the autonomous component. Separate inverse-coordinate membership and small-value uniqueness remain explicit.

## Visual inspection

Rendered and inspected pages 1, 19, 21, every page 32–48, and page 71. These cover the abstract/margins, retained tube coordinates and disc limits, both new initial weight statements, the weighted relative-scale inequality, the complete frozen-graph local passage, operator comparison, explicit preglue, composition branch, end phase/branch, closeness and collar topology. All equations and prose fit cleanly without collision, clipping or margin overflow. The displayed piecewise preglue fits its text column.

The first 31 revised pages have exactly the same text and glyph geometry, character by character, as the preceding reviewed 81-page edition. Thus the previously inspected complete proof region 15–23 is unchanged; the identity is recorded in `prefix-geometry-comparison.json`. All 83 pages also passed the independent page-bound character check.

## Citation mechanism and checker applicability

The citation/margin preamble remains byte-identical across the peer and merged source. It uses deferred selectable page-stream margin notes, rather than locked margin Watermark appearances. The standard locked-margin annotation checker exits 1 on the exact peer baseline too (`78 pages, 0 margin appearances`); `baseline-standard-margin-audit.json` records that result. This is a checker applicability limitation, not a passed locked-margin test or evidence of regression in the actual established mechanism.

Root previously ran a native PDFKit probe on both the 75-page baseline and the preceding revised 81-page PDF: 52 working margin links, 41 **rectangular body-region selections** beside notes, every page copyable, zero errors. This tests those rectangular selections and link hit targets; it is not a full-body-copy isolation test. That receipt must retain its actual artifact scope; this reviewer does not relabel it as a new run on the 83-page merged PDF. The present review separately verifies byte-identical mechanism, unchanged URI targets/multiplicities, clean visual margins and successful extraction from every current page. Root owns any fresh native PDFKit check of the final merged artifact, with the same explicit rectangular-selection scope.

## Reproducibility

The exact used read-only `reindex_review.py` is copied into this output directory. It reuses the unchanged 6309 normalization, label, matching and ambiguity helpers without executing their build/write code. It reads the exact peer TeX/PDF and the peer `proof-reduction-3282-equation/paper/{compiled-labels,build-provenance}.json` through `git show`, verifying all original hashes; it never rebuilds the baseline. Both editions use the available pypdf extractor with identical normalization/header handling, and page geometry is independently checked with pdfplumber. All outputs are confined to this temporary review directory.
