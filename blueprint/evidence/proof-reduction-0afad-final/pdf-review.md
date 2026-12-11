# Independent final manuscript and PDF integration review

Reviewer: `external_reuse`. Date: 2026-12-11.
Integration baseline: `87902d293203e075fdf8d377aa7db3c0acc51da7`.
Previously accepted manuscript: `603514a5dbb16ddf3b2222c45f1e074bbb09b237`.

**Disposition: accepted.** The current PDF preserves the accepted
mathematical source and checked visual presentation. All 88 manuscript
reading ranges have been verified against the actual rebuilt PDF,
including the corrected semilinear-swap search and six label-preserving
range extensions.

## Exact artifact identities

| Artifact | Independently verified SHA-256 |
| --- | --- |
| Current TeX | `34ceba2d263a20e4005ca35cb354025e25a782ad561f73e370dd0f691c5fbcae` |
| Current 71-page PDF | `f9c8859c281a3f3cb9e0f5721888aecb53f31d3299b7a990974edd730eced347` |
| Previously accepted 71-page PDF | `afe94f8aa12df7c8d56fdf479e3fb312ab8dfae1bdb167773fb83f8791aa7b1d` |
| Current `blueprint/math-references.json` | `2e863df4ced7992b6ebd60ba51a656ffde415f41c80820fb618dcccd7b5ec30a` |

The current TeX is byte-identical to the accepted source at `603514`.
Before integration, main's TeX at `87902d` was byte-identical to the
earlier `fc0994` checkpoint. Reusing the final source therefore overwrites
no independent manuscript edits from concurrent main changes.

The current PDF has 71 pages. Text extraction from **every one of the 71
pages** is exactly identical to the corresponding page of the previously
accepted PDF. The PDFs have different byte hashes, so byte identity of
the PDFs is not asserted. Their verified text and image identities are
the basis of this review.

The previously accepted PDF is preserved in this evidence directory as
`paper/prior-reviewed.pdf`, with the exact previous-PDF hash listed above.
Readers therefore do not need access to the local review commit to
reproduce the comparison.

The current TeX, PDF and reference hashes equal their respective entries
in `paper/build-provenance.json`. That receipt reports successful
three-pass compilation, all 78 labels and their numbering preserved,
all 88 manuscript searches matched, no overfull boxes and no text spans
outside the page. These compilation results are distinguished from the
independent identity and range checks below.

## Actual page renders and visual review

The reviewer freshly rendered all fourteen previously inspected pages
from the **current PDF**, using PyMuPDF at scale 1.25:

`1, 7, 10, 11, 12, 13, 14, 15, 16, 17, 33, 34, 35, 36`.

For every page, width, height, channel count, alpha setting and the
complete decoded pixel buffer are identical to the earlier inspected
PNG. This compares actual raster pixels, not filenames, PDF text or
an inferred consequence of identical source. The seven current generated
previews also match these fresh renders exactly. Per-page pixel hashes
and dimensions are recorded in `paper/pdf-identity-review.json`.
All fourteen images have durable repository paths in that receipt. The
seven supplementary images are preserved as
`paper/review-page-07.png`, `paper/review-page-11.png`,
`paper/review-page-12.png`, `paper/review-page-14.png`,
`paper/review-page-15.png`, `paper/review-page-17.png` and
`paper/review-page-36.png`; their copied bytes match the originals and
their decoded pixel hashes match the existing identity receipt. The other
seven are the current build's `paper/preview-page-*.png` images.

Consequently the prior visual findings apply unchanged: the abstract is
legible; the complete local boundary sums and index display are intact;
`G_R` and `g_R` remain distinct; the corrected relative shear visibly uses
`sigma_1-sigma_0`; the actual displacement and nonzero centre residual
are preserved; and the eventual phase normalization and every-tail
coverage argument continue legibly across the page boundaries. The
ordinary “param-” / “eter.” hyphenation across pages 35-36 remains
nonblocking. There are no unresolved visual defects in these pages.

Two additional current pages, **62 and 63**, were rendered and visually
inspected to verify the semilinear reference. Their saved images are
`paper/review-semilinear-page-62.png` and
`paper/review-semilinear-page-63.png`. Page 62 contains the factor-swap
heading and character identities. Page 63 contains the transported
strip-weight identity, coefficient display (38), square-zero products
(39), semilinear relations (40), and the conclusion `D=0`. Both pages
are clear and unclipped. This gives **sixteen pages of visual evidence**:
fourteen with exact transfer of the earlier inspection and two newly
inspected pages.

## The semilinear reference correction

The old phrase “The factor swap” occurs on both pages 59 and 61 of the
70-page baseline PDF. The old reading range 59-61 has midpoint 60, so
distance to that midpoint alone cannot choose the intended occurrence.
The independently compiled old label `eq:vertex-swap-relations` is on
page **61**, and the old selected match now correctly uses that page.
The page-59 occurrence concerns the geometric action on strip spaces;
it is not the semilinear coefficient argument.

The current search is the unique phrase
**“The factor swap. The automorphism”**, which matches page **62** of
the new PDF. The current compiled equation label is on page **63**.
The independently inspected images confirm that these are the beginning
and conclusion of the same semilinear calculation. The reading range
is therefore **60-63**, containing both the unique heading and the
referenced equation/cancellation. Its search, actual matches, compiled
label and range agree in the current reference JSON and reindex receipt.

The builder's tie rule uses the compiled-label distance only to resolve
an equal primary distance. It still rejects unresolved equal scores.
The longer current search removes the ambiguity for future readers.
This changes reference metadata, not the mathematical source or PDF.

## All 88 current reading ranges

Every manuscript reference was independently checked against the actual
new PDF and its actual baseline PDF. For each of the 88 records:

- The recorded old selected match is an actual occurrence inside the
  old reading range.
- The complete actual new match list agrees with the reindex receipt.
- The selected new occurrence is contained in the current reading range.
- The current range agrees between `math-references.json` and the
  reindex receipt.
- When the old range contained its compiled statement/equation label,
  the new range still contains the corresponding new compiled label.

The last check caught six pagination regressions, now corrected by the
builder's general rule preserving an originally included label:

| Reference | Initially shifted range | Accepted range | Compiled label retained |
| --- | --- | --- | --- |
| `r-end` | 26-28 | 25-28 | `prop:cone`, page 25 |
| `r-native-reversal` | 58-60 | 58-61 | `eq:antipodal-strip-reversal`, page 61 |
| `r-local-trace-topology` | 49-49 | 49-50 | `eq:local-trace-transverse-bound`, page 50 |
| `r-semilinear-swap` | 60-62 | 60-63 | `eq:vertex-swap-relations`, page 63 |
| `r-height-conjugacy` | 58-60 | 58-61 | `eq:antipodal-strip-reversal`, page 61 |
| `r-height-stationary` | 58-60 | 57-60 | `lem:vertex`, page 57 |

All six extensions are recorded in the build provenance, and all 88
current ranges pass the independent check. External reference records
are unchanged. The actual current reference-file hash matches the
build provenance exactly.

## Evidence and limits

`paper/pdf-identity-review.json` records the actual artifact hashes,
all fourteen raster comparisons, the two additional inspected images,
all 88 individual range checks, the compiled-label preservation results
and the semilinear search verification.

This review did not edit the TeX, PDF, existing validators, old
`proof-reduction-0afad` evidence, or any pinned graph/Lean acceptance.
It accepts the manuscript integration, rendered result and current
reading references. It does not assert a new Lean build or completion
of any remaining analytic construction.
