# Independent review: the same original filled levels and matched squares

## Binding and verdict

Reviewed source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMatchedFilledLevelSquares.lean`.
Exact blob: `1fd3a9e7e1ecab064e244b7b933c215266ddb27f`.
Inventory: four public theorems, two public definitions, and three declared private helper theorems.

The mathematical and source contracts pass this independent review. No source correction is requested. This is a source review, not a compilation or standard-axiom acceptance receipt.

Exact primary sources read:
- `ContinuationChordMatching/Chain`: `219709916ec6560de80fd71bf4612f0d4ff88a4e`;
- `ContinuationBubbles/CylindricalBubbleAllSiteLevels`: `8c1401d42603575d29767fb9e886c591de6cbfab`;
- `ContinuationCentralEquationPassage/NativeLevelDensityBudget`: `08eafbb5e919daae82b8655a2a4c60324eefee07`;
- `ContinuationMovingCoefficientLabels/NativeView`: `e84f3ec294998e1c4ac69a5da8da4b9b4391a7a4`.

I additionally read the pinned local definitions of `selectedBubbleWindowMap`, `realUnpunctured`, and `Continuous.ext_on`.

## Same original A, C, and clock

The supplied chain C is indexed by exactly A.ordered, A.centralPunctures and A.centralLimit, with the original sequence u. The source neither constructs a replacement chain nor takes a new subsequence.

For the central level, the two completed maps agree off the same physical central punctures because A.centralRemoval and C.central.agrees both identify their maps with the same centralLimit.

For an escaping index j, A and C may retain different finite exceptional sets and different recorded escaping-limit functions. The proof removes their finite union. At any remaining point, A.endPackets supplies convergence of the exact original selectedBubbleWindowMap with clock A.ordered.subsequence and centre A.ordered.centre j. Applying native_escaping_real_readout to C's profile yields convergence of that identical sequence at the identical centre. The definition of selectedBubbleWindowMap is precisely the compact-shift map appearing in the native readout. Hausdorff uniqueness therefore identifies the two limits pointwise. No comparison of unrelated selections is used.

The argument does not need the two exceptional sets to be equal or empty. It does not infer equality of the recorded signs merely from target-value equality.

## Extension to the entire closed strip

The private density helper fixes the transverse coordinate of the point being filled and varies only the real coordinate. The finite set of first-coordinate projections contains every excluded point on that horizontal line. Its complement is dense in the real line, including when the fixed transverse coordinate is either boundary edge.

Both maps restricted to the line are continuous, and the line stays in the closed strip because its transverse coordinate is fixed. Continuous.ext_on gives equality on the entire line and hence at the original point. This proves full closed-strip equality at every original and additional exceptional point, including boundary punctures.

The helper uses only continuity and Hausdorff separation; it does not assume removability of a difference or any extra PDE.

## Material definition bodies

Both public definition bodies must be printed losslessly by the future exhaustive audit:

1. `CylindricalBubbleAllSiteLevelReadback.matchedLevelSquare` is the literal central strip map at A.ordered.zeroIndex and the literal corresponding C.level strip map at every other index.
2. `CylindricalBubbleAllSiteLevelReadback.matchedLevelChords` is `Fin.cases o.val C.inPath`: the original full output path followed by the actual full input paths of C.

There is no arbitrary class representative, filled map, chord, or sequence hidden in these definitions.

## Public theorem contracts

All names below are under `JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback`.

- `filledLevel_eq_matchedLevelSquare`: proves EqOn of A.filledLevel and the physical strip map of the deterministic C square on the entire closed strip. It uses the central/escaping identities above and no matching assumption.
- `matchedLevelSquare_labels`: retains the original central moving lower trace or the original escaping endpoint lower trace, then applies the established inclusion into movingCoefficientLower. The upper trace remains the actual Uret.
- `matchedLevelSquare_full_chord_readback`: under exactly C.Matched, identifies both original outer paths, both common labels, and the complete left/right path of every square. The successor/castSucc calculation uses the original adjacent equality C.inPath k.castSucc = C.outPath k.succ with the correct orientation.
- `matchedLevelSquare_coefficient_class`: identifies signedSquareClass with false/true signs with the coefficientView polygon class of the same central or escaping map. NativeView confirms that coefficientView preserves the original map and uses these exact signs.

The output is in the common coefficient pair. This module alone does not assert a collared-class telescope, final forest conservation, or equality of arbitrary frozen data. Those are separate integration steps.

## Acceptance requirements

The future batch needs all six declared public heads, including both definitions and their complete bodies. Its actual-origin traversal must include the three private helpers and generated dependencies; the four theorem print commands alone are not an exhaustive module audit. No compiled or axiomatic acceptance is claimed here.
