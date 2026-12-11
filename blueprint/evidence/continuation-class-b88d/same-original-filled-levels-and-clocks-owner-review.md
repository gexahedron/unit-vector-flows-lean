# Same original filled levels, matched squares, and actual collar clocks

Status: both source contracts independently reviewed; executable validation remains pending. No production source, inventory, branch, or run is changed.

## Exact sources

- `OriginalMatchedFilledLevelSquares.lean`: `1fd3a9e7e1ecab064e244b7b933c215266ddb27f`.
- `OriginalMatchedLevelClocks.lean`: `5d983f63cee95d0fa5e231d6f83f58399e64f695`.
- Exact matched-chain primary: `219709916ec6560de80fd71bf4612f0d4ff88a4e`.
- Exact actual all-site level primary: `8c1401d42603575d29767fb9e886c591de6cbfab`.
- Actual packing/level readback primary: `0152bf08546883f2e25340b2e4e59c52f2a69c0a`.
- Native coefficient view primary: `e84f3ec294998e1c4ac69a5da8da4b9b4391a7a4`.
- Accepted deterministic full-chord packaging reference: `fa9996cff5d7edf21fd625338cf46b7d80ebb1ff`. Its no-puncture convergence argument is not reused.
- Independent first-source review: `2480d2a64c9ee383a3af890622538b40f99a0c45`. Clock-companion independent review: `ee98e72171dd2940bd41700785d3c644615bf339`.

## Same-map identification

The supplied A and C share exactly A.ordered, its original subsequence and centres, and the same central punctures/limit. An escaping C.level may contain a different finite exception set and a different escaping-limit witness. A.endPackets and C.level.profile.limit nevertheless give pointwise limits of the identical selected original map at every point outside the union of those two finite sets. Hausdorff uniqueness identifies the limits there.

Both completed physical maps are continuous on the entire closed strip. At each fixed transverse coordinate, the complement of the finite set of first coordinates of the exceptional union is dense on the full real line. Restricting both maps to that horizontal line and applying continuous equality on a dense set identifies them at every point, including both boundary lines and all recorded exceptional points. No assumption that either exceptional set is empty is present. The proof already works on the ordered clock and needs no additional packing refinement or selector.

The central case uses its already common limit and the same finite-extension argument.

## Deterministic squares and complete paths

The square at the existing zero index is C.central.strip.map. Every other square is the actual C.level.strip.map. The chord list is the original output followed by C.inPath. C.Matched supplies all consecutive full-path identifications and the two original exterior chords. The coefficient-label memberships use the existing moving-track inclusion, leaving every map and upper label unchanged. The signed square class is exactly the coefficient-view class of that same central or escaping continuation strip.

## Actual clocks and native pieces

The compactified coordinate is the identity on the central level and the recorded negative/positive endpoint on an escaping level. C.level_sign ties these values to the original finite centre order. The finite-order calculation gives all adjacent finish/start equalities and both exterior endpoint values.

The real profile clock is movingBoundaryClock forward composed with that compactified coordinate. In particular the central real clock remains the original smooth interpolation; it is not replaced by the raw interval coordinate. Continuity follows from the existing continuous_movingBoundaryClock theorem. Applying the same function to the coordinate endpoint equalities yields the exact real clock identities required by the collar telescope.

The dependent native piece stores the original datum, analytic lower track, and original continuation strip. The escaping strip is its existing toContinuation view. Only equal complete input/output paths are reindexed to C.inPath/C.outPath. A separate map theorem proves that this package has the same matchedLevelSquare; the lower-label theorem identifies its actual track with the height profile of its actual real clock.

Thus the package discharges the complete-path/clock interface of ActualCollaredForestClassTransfer373259 without assuming an outgoing class identity or changing the original frozen forest. The completed-state body convergence and coefficient class equality are still provided by the separately constructed original forest surgery and continuous sewing.

## Future audit surface

The two modules have eight public theorem heads and five deterministic public definitions. Every definition body, generated declaration, full compiled type, and recursive axiom dependency must be retained by the eventual exhaustive origin audit. This source review makes no claim that such compilation has occurred.

No new blueprint hypothesis or obligation is introduced, and no paper correction follows from the previously forgotten witness equalities.

## Concrete transfer instantiation

For each j put q(j) := A.matchedLevelContinuationPiece C j. In ActualCollaredForestClassTransfer use levelData(j)=q(j).1, levelLower(j)=q(j).2.1, levels(j)=q(j).2.2, inputs=C.inPath, outputs=C.outPath, and clocks=A.matchedLevelProfileClock C. Use C.Matched.2.2 for inner complete paths, C.Matched.1.symm and C.Matched.2.1.symm for the exterior paths. The profile-clock data theorem supplies continuity and all endpoint clock equalities; the piece-lower theorem supplies the literal graph labels. The original real clock is movingBoundaryClock forward, and the collar window is the same buffered window WB used by the original selected family.

The piece-map equality and filledLevel equality identify the same native levels in the continuous sewing output. Boundary proof arguments are irrelevant proofs of the same literal coefficient memberships. No extra relation between independently chosen completed strips is needed.
