# Independent review: actual matched-level clocks and continuation pieces

Reviewed source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMatchedLevelClocks.lean`, exact blob `5d983f63cee95d0fa5e231d6f83f58399e64f695`.

Verdict: source-level mathematical contracts pass. No source correction requested. Compilation and exhaustive actual-origin acceptance remain pending.

## Exact primary bindings

- Same-map and deterministic square/chord source: `1fd3a9e7e1ecab064e244b7b933c215266ddb27f`, independently reviewed in `2480d2a64c9ee383a3af890622538b40f99a0c45`.
- Original matched chain: `219709916ec6560de80fd71bf4612f0d4ff88a4e`.
- Actual original all-site levels: `8c1401d42603575d29767fb9e886c591de6cbfab`.
- NativeSelectedContinuationSectionGauge at production d834: `30bb8c018447c33f6f36fd740cca65f425d3a2ea`.
- Read the exact defining movingBoundaryClock, movingProfile and movingLowerTrack declarations in NativeCylindricalSelectedComparisonGeometry.

## Actual clock, not a replacement interpolation

The compactified coordinate is q at the original zero index and the recorded endpoint on each escaping level. The supplied C.level_sign converts its existing sign to the original finite ordering relative to A.ordered.zeroIndex. Thus adjacent compactified endpoint coordinates agree; the first coordinate starts at chordStart and the last ends at chordFinish. This also covers a chain of length zero.

The real-valued profile clock is exactly `movingBoundaryClock forward ∘ matchedLevelCoordinate`. The actual movingBoundaryClock definition uses the original smooth transition and reverses it when forward is false. The new source correctly keeps this clock rather than substituting the raw compactified interval coordinate.

Continuity is obtained from the existing continuous_movingBoundaryClock theorem. All inner and outer real clock equalities are congruences of the established compactified identities, with the orientation required by the collar telescope.

## Same original continuation pieces

The private sameFullPaths construction substitutes equal complete input and output paths. Its map readback is proved by those equalities, so it does not introduce a new analytic map, datum, equation, or homotopy.

matchedLevelContinuationPiece keeps:
- the exact K.family.data c and moving lower track at the central index;
- the exact autonomous Aret continuation datum and constant original signed lower track elsewhere;
- the original upper brane in both cases;
- the supplied C.inPath and C.outPath, transported only along their defining equalities.

Its map theorem returns the exact matchedLevelSquare from the previously reviewed same-map module. Its lower-track theorem unfolds the actual movingProfile definition to obtain the literal graph height at the actual real profile clock and the original compact support. The buffered original window WB is retained.

## Declaration inventory and body requirements

All public heads are under `JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback`.

Three public definitions, whose complete bodies are material:
1. matchedLevelCoordinate;
2. matchedLevelProfileClock;
3. matchedLevelContinuationPiece.

Four public theorems:
1. matchedLevelCoordinate_data;
2. matchedLevelProfileClock_data;
3. matchedLevelContinuationPiece_map;
4. matchedLevelContinuationPiece_lower.

Private sameFullPaths and its map lemma, plus the order-readback helper, also belong to the source's actual-origin dependency audit. The definition bodies matter because they identify the actual interpolation and the actual dependent continuation pieces.

## Integration boundary

No new subsequence, completed strip, original site, or matched chain is selected. This is the same-C clock/package input to the separate coefficient-to-collared telescope. It does not itself assert the final coefficient identity or full conservation. The future audit must include all seven public declarations and the three public definition bodies, beyond the four theorem print commands.
