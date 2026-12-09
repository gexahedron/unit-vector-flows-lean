# Endpoint convention review for continuation class local constancy

**Reviewed source:** `e2d34d49e85ba37795b5ff025d9334c5fdcfef61` in `gexahedron/unit-vector-flows-lean`.

**Action:** `transverse-test-image--continuation-class-local-constancy`.

**Conclusion:** The manuscript and this action use the same oriented physical square and the same integral labelled class. The repository's operator names `input` and `output` correspond to the manuscript's positive and negative ends, respectively. This naming convention creates no mismatch in the local-constancy proposition. No proof or manuscript edit is required by this check.

## Exact endpoint dictionary

The manuscript, [paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L707), calls the negative end `x` and the positive end `y`, and writes the boundary as `e_y - e_x`.

The native structure in [JainFirst/Floer/ContinuationCore.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Floer/ContinuationCore.lean#L75) fixes `output t` at `(chordStart, t)` and `input t` at `(chordFinish, t)`. The longitudinal parameter identification is explicit in [JainFirst/Pairwise/StripNativeLabelledClass.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Pairwise/StripNativeLabelledClass.lean#L126): `nativeExtendedParameter_bot` is `chordStart` and `nativeExtendedParameter_top` is `chordFinish`.

| Physical end | Manuscript name | Native name | Compactified side |
| --- | --- | --- | --- |
| Negative longitudinal end | `x` | `output` | Left, `chordStart` |
| Positive longitudinal end | `y` | `input` | Right, `chordFinish` |

Thus a manuscript strip with ordered ends `x, y` is read in the native structure with `input := y` and `output := x`. This translates endpoint names; it does not reverse the longitudinal coordinate or modify the map.

## The signed class keeps its orientation

[JainFirst/Pairwise/ContinuationNativeLabelledClass.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Pairwise/ContinuationNativeLabelledClass.lean#L52) defines the native continuation class using the lower triangle minus the upper triangle and the lower labelled side minus the upper labelled side. Its `nativeLabelledSquare` explicitly places `output = xMinus` on the left and `input = xPlus` on the right. The same source proves that the labelled-square and continuation classes agree; no sign reversal is inserted.

The full-chord theorem `signedSquareClass_boundary` in [JainFirst/Floer/SignedSquareClassCore.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Floer/SignedSquareClassCore.lean#L99) records the forward right chord minus the forward left chord, together with the original lower and upper labelled endpoint pairs. Consequently the endpoint dictionary gives exactly

`e_input - e_output = e_y - e_x`.

The triangulation calculation `d_squareTriangles` in [JainFirst/StripRelativeClassSquareCore.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/StripRelativeClassSquareCore.lean#L307) has the same orientation: bottom minus top plus right minus left.

## What this action preserves

The geometric core [JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/Class.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/Class.lean#L38) fixes the complete `output` and `input` paths at the left and right sides throughout the homotopy. It passes those arguments as `output input` to `signedSquareClass_eq_of_fixed_end_homotopy`, whose exact order and full-path conditions are visible in [JainFirst/Floer/SignedSquareHomotopy.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Floer/SignedSquareHomotopy.lean#L86).

[JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/RegularWitnessReadback.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/RegularWitnessReadback.lean#L42) then reads equality in the original `polygonClass`. In the moving case, [JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/e2d34d49e85ba37795b5ff025d9334c5fdcfef61/JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean#L41) copies `map`, `atOutput` and `atInput` verbatim and proves the unchanged signed-square readback; only the stated lower coefficient support is enlarged.

The new attachment and consumers in `JainFirst/Unconditional/ContinuationClassLocalConstancy/Main.lean` and `JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean` prove local constancy for every required native fibre while retaining both complete paths and the literal class. Quantification over all fixed endpoint pairs translates directly through the dictionary above. No directional count, count-matrix sign, determinant orientation, or chain-map convention is asserted by this action or certified by this narrow review.

This note adds no theorem acceptance and changes neither the mathematical-review blob `0896f951926692fe7f457fa4a3867701b95b85ee` nor the source/run/request acceptance pins. Fresh compiler and independent artifact gates remain separate requirements.
