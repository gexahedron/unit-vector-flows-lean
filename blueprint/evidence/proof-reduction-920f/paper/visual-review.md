# Manuscript build and visual review

The revised manuscript builds successfully with its original kpfonts text and newpxmath mathematics selections. The delivered PDF has 65 pages, compared with 64 in the reviewed c20e46 baseline. The project paper builder ran three pdfLaTeX passes on each edition. All 78 existing labels and their numbering are preserved; all 88 manuscript reading locations match the revised PDF; all 118 mathematical references remain present. The 688 active node/reference bindings and external sources are preserved.

The final build has no undefined references or citations, missing characters, font warnings, overfull boxes, or text spans outside the page. All 19 PDF fonts are embedded Type 1 fonts with Unicode maps. The source and final PDF hashes are recorded in `build-provenance.json`; its GitHub event fields are null because this is the local build.

## Visual inspection

Pages 1, 29, 30, 37, 38, 40, 43 and 44 were rendered and individually inspected. These include the title and abstract, both pages containing the new weight-constancy proof, and every page with one of the eight coordinate-wording edits. The shear-clock display, boundary-count paragraph, equations, proof markers, headings and page numbers are clear. No clipped or overlapping content was observed.

The final log reports three underfull boxes in the bibliography and 20 margin-note movement warnings. Pages 64 and 65 were additionally rendered and inspected: the bibliography is readable, with the expected justified spacing and no clipped entries. The exact checks, reviewed images and their hashes are listed in `visual-review.json`.

## Isolated local toolchain

The standard host command initially could not find its generated TeX format/database, and several required packages were absent. The fallback uses an isolated process-local TeX tree, a generated format from the installed LaTeX source, and five official CTAN archives checked by exact SHA-256. It changes no system configuration or manuscript source and disables automatic bitmap/font generation.

`local-toolchain/tex-environment.json` records the engine, package versions, archive hashes and configuration. The accompanying input manifest records 214 loaded files; the bootstrap and environment scripts reproduce the setup on the same base TeX distribution. The trial receipt in that folder concerns the preliminary source build, while `build-provenance.json` binds the final baseline/revised build and delivered PDF. The paper builder itself was not changed to bypass any check.

The manuscript adds the homotopy weight-constancy proof and bounded terminology edits. The proposed recovered-index shortcut was withdrawn and is absent. This review concerns typesetting and reference integrity; it does not assert a new Lean formalization.
