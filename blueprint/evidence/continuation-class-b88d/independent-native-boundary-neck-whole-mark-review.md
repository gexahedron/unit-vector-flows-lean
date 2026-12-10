# Independent review: native boundary-neck whole-mark control

## Source and acceptance scope

Reviewed the complete `JainFirst/Unconditional/ContinuationLevelClass/OriginalNativeBoundaryNeckWholeMark.lean`, blob `162cd4c696c45d4259fe7165a8d70a8fed014bd3` (278 lines, three public heads).

This is a mathematical/source-contract review, not compiler or axiom-audit evidence. The source is an isolated candidate outside the current 28-root inventory. It supplies the analytic whole-annulus image consumer needed by the vacant internal-disc branch. It does not assert complete junction classification or integral class conservation.

## Small adapted chart

`exists_boundary_neck_whole_mark_control` starts with the existing adapted chart at the actual Lagrangian reference point. It uses continuity of the inverse chart to choose a smaller compact coordinate ball whose inverse image lies in the caller's arbitrary neighborhood Vmark. Its radius remains below the original adapted radius, so both inclusion in the chart target and the quantitative taming bound are inherited.

The call to `exists_boundary_neck_chart_localization` is exact: the padded annulus, original equation, actual trace, compact confinement, and one near outer anchor are all retained. That existing theorem provides both chart-source inclusion and coordinate confinement in the chosen smaller ball. Applying the inverse chart and its left-inverse identity gives MapsTo of the entire closed annulus into Vmark.

This is not an inference from small mass alone. The invoked localization theorem already proves its conclusion using the actual boundary shell estimate and `exists_boundary_neck_power_estimate`. Those analytic ingredients control annuli whose modulus may diverge. The smaller chosen target chart turns that established localization conclusion into the requested image bound.

## Locally tame open graph

`exists_open_boundary_graph_neck_whole_mark_control` restricts the same original graph to its actual tame open neighborhood U. The lifted compact carrier has image exactly K; compactness follows through the subtype embedding without a reversed equality transport.

I checked the exact contract of `exists_open_boundary_graph_window_lift` in `BoundaryNeckResidualOpen.lean`. It returns a lift that agrees with the original map on HP intersect O, the closed-source within-derivative equation, and equality of area densities on the positive half-plane. The new proof uses that density identity almost everywhere on the padded annulus; the real boundary has zero planar measure. Its trace and outer-anchor readbacks stay on the same original map. The lifted whole-image conclusion is then transported back through the same subtype value map.

No new equation is imposed on a patched or surgically modified complement.

## Native signed source and actual gauge

`exists_original_native_signed_neck_whole_mark_control` uses the actual signed source chart B and the original inverse graph gauge G.symm. The reference graph point is exactly G.symm(q,p), with the actual graph Lagrangian membership hpL explicitly supplied.

I checked the full defining contract of `exists_signed_gauged_boundary_neck_data` in `BoundaryNeckAttachmentSignedData.lean`. It gives the same signed graph's smoothness, equation, source-domain inclusion, and the bound

```text
graph area on T ≤ C * (literal source area of T + original local continuation mass on T),
C > 0.
```

The new helper chooses the threshold δ/C, so the exact native padded quantity implies the graph-area threshold δ. The neighborhood is pulled back through recover = Prod.snd composed with G; recover(G.symm(q,p))=p, and the same inverse identity reads every original value back at the end. No label, density, gauge, or source-coordinate substitution is hidden.

The native theorem's footprint remains the whole padded annulus, including every source point. It assumes the actual PDE and trace only on the supplied original window. There is no image-smallness, diameter, chart-confinement, residual-class, or auxiliary-exception-filling hypothesis.

## Quantifiers and remaining composition

The three heads choose positive geometric/analytic thresholds before seeing the individual curve and annulus. They produce MapsTo of the complete closed annulus, including the boundary edge. They introduce no subsequence or change of clock.

The subsequent moving/cylindrical producer must still supply the existing graph inputs, actual outer anchor, signed footprint fence, and original padded-mass conclusion. The current `OriginalMovingVacantPaddedMass` result has the needed order: for every fixed sufficiently deep cut pair, eventually the full padded quantity is small. A threshold N uniform across all cut pairs is not claimed or needed.

The occupied branch is complementary: actual nearest-child geometry excludes the finite auxiliary exceptions before locally uniform evaluation. This helper does not fill genuine bubbling points or assert that all occupied exceptions are removable.

## Dependency source review

I read the full candidate and the exact existing localization proof in `BoundaryNeckAttachmentLocalization.lean` (baseline `03bf2a578f0ba56c62596f697816718af51d43bc`), together with its chart/power usage, the complete open-window lift, and the complete signed native data/area-bound theorem. No mathematical gap was found in the candidate's stated scope.
