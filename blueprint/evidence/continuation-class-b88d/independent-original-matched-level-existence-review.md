# Independent source review: same original matched-level existence

Source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMatchedLevelExistence.lean`, blob `c459ca2d566741323d0c97f65170dac035041f58`.

Result: source-contract and mathematical review passes. Compiler and exhaustive-origin acceptance remain pending.

The only public theorem is `JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.exists_same_original_matchedLevelChain`. It constructs a matched chain indexed by the supplied A.ordered, A.centralPunctures and A.centralLimit, using the same original u, manuscript family, energy bound and edge condition. It makes no new ordered-level or original-sequence selection.

## Literal retained witnesses

The local hFilled is an exact repackaging of A's fields into OrderedFilledPunctureLevels. I compared the complete field order against FilledCore 8978c9fa9318ef551be685accab069113ce043a7 and the actual A structure in Levels 8c1401d42603575d29767fb9e886c591de6cbfab:
- centralFilled and centralRemoval are unchanged;
- all end signs, finite punctures, limit maps, test sets, radii and filled maps are unchanged;
- each endPackets pair retains its original escaping-profile witness and removal witness;
- originalBudget is reused literally.

No energy ledger is reconstructed and no second puncture removal is run. The central outcome's constant upper track is definitionally the required constant-track composition.

## Existing matching theorem applicability

The generic exists_matchedLevelChain declaration in Chain 219709916ec6560de80fd71bf4612f0d4ff88a4e requires central and autonomous full-chord completion, compact target carriers, original escaping limits, exact end rays, finite complete chord sets, original endpoints, the sequence energy bound, the ordered central witness, the residual neck mass and the filled levels.

The new proof supplies all of these from the same actual data:
- actual product-form nondegeneracy;
- selectedMoving_levels from ChordEndsPaper f8484f4a67ebd3c94b79dbd666311dd015a21d69;
- selectedMoving_autonomous from MatchingPaper cebc23e555712acf98110e37a00c3aac8b18f2fb;
- the actual compact cylindrical perturbation region;
- retained original escaping limits, retaining their concentration and native-limit fields;
- the exact endpoint rays with rN=0 and rP=1;
- actual retained finite chords and the literal original o and i;
- A.central, A.residual and the literal hFilled above.

This matches the original cylindrical matching producer in Cylindrical 45214ee01a2719464d211bc5d30a2f74f2824d0e while avoiding its input repackaging into a fresh existential ordered-level output. The generic matching theorem may choose completed chord strips, as intended; the previously reviewed same-map adapter identifies those strips with A's retained filled maps by uniqueness on the original clock. It does not change A.

## Scope

The theorem discharges the C.Matched input of the integrated coefficient consumer on the same A. It does not itself state coefficient or collared class conservation. It adds one theorem, no public definition or structure, and no new analytic assumption beyond the original energy bound and edge condition. The bare print-axioms command is not compiler evidence; the upcoming actual-origin audit must require this head explicitly.
