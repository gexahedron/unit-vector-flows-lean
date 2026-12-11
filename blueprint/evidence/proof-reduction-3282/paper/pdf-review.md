# Rendered manuscript review

Reviewer: `mathematical_review`, 11 December 2026.
Build baseline: `955a0083379ff33fa7b0405ab27ae731784b13f3`.

**PASS.** I inspected the rendered images of pages 1, 33 and 34
using image viewing, and compared the active TeX with the separately
reviewed composition-pregluing paragraph. The complete draft occurs
verbatim in the active manuscript. Its corrected cutoff direction,
component shifts, boundary argument and finite-carrier threshold are
unchanged.

Page 1 retains the title, abstract, introductory equation and marginal
references with readable spacing and no collision. The composition
paragraph on page 33 is clearly separated from the preceding compactness
discussion. Both displayed formulas are legible, correctly aligned and
contained in the text block. The piecewise preglued-map formula shows
the correct three domains and sends the left and right regions to the
corresponding component. Its surrounding explanation states the larger
chart band and smoothness across both seams. No symbol or line is
clipped.

Page 34 continues with the explicit threshold and moving-boundary
argument, then the original longitudinal-L2, finite-energy and class/index
arguments. The page break is between paragraphs and leaves neither a
formula nor its condition separated. The energy inequality and index
identity render without overflow, and the text continues naturally to
the original open-embedding discussion.

I rehashed the actual manuscript TeX and PDF against the build receipt:

- TeX SHA-256: `acf6226eea4f1fd5aeffe1e0555950afad98bcdc62f2717382f08ed3c02b9ab0`.
- PDF SHA-256: `83c1a44fa837b54a89a3b91a3b44e541422471eddf8a34a11f55121df4b9a3c4`.

Both match. The build receipt records 76 pages, preservation of all
79 previous labels, all 88 manuscript reading locations matched,
651 active bindings, no overfull boxes and no text spans outside page
bounds. These machine checks are consistent with the inspected rendered
pages. No active manuscript change is requested by this review.

This review adds only this file. The previously reviewed
`composition-prose-review.md` and original 6309 evidence are unchanged.

## Final initial-weight refinement: root visual review

After the initial common-weight choice was made explicit, the parent reviewer inspected the regenerated pages 31, 33, 34 and 64. The delta bound and weighted scale inequality are legible, both preglue formulas remain intact across the page boundary, and the full seam/boundary/threshold argument remains readable. No clipping, overlap or missing glyph was observed. Page 1 is unchanged in content and was already inspected. This review supersedes the earlier PDF hash for final delivery.

Final TeX SHA-256: `f143c6c96790d3c85660f001869aad152c5aba7c712764a3b74ec7e272b6e8eb`.

Final PDF SHA-256: `b48847827ce577f36a71b5ac85ec004249265ff7774f9013c01cd2ab7a332ff6`.

The final receipt verifies 76 pages, all 79 retained labels, all 88 reading locations, 651 active bindings, no overfull boxes and no text outside the page.
