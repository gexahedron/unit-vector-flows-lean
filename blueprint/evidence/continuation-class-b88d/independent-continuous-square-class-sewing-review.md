# Independent review: continuous complementary-square class sewing

Repository: gexahedron/unit-vector-flows-lean  
Proposed module: JainFirst/Unconditional/ContinuationLevelClass/ContinuousSquareClassSewing.lean  
Reviewed draft: **b28b8e13538167e7191ce9026797a7c84025f97c**  
Scope: three public theorem heads, isolated outside the frozen 15-owner validation batch.  
Disposition: **PASS for mathematical contract and source composition. Compiler verification is pending.**

## Sources read

I read the complete draft and these exact dependency sources:

- FinitePhysicalSewing.lean, blob ce484eb5a4e29170181116f77286c9457fc49f4c, fetched at 92ddb586935cd4cd0b05a08ec44e80a5bcb5b068.
- BubbleFreeClassReadout.lean, blob 412cb04ffa02752e15da814a94a4f6431cd57697, fetched at the same head.
- CompactReferenceSquareHomotopy.lean, accepted blob 4a8eb620dd1c7252ff785d420f6aeb5744568fe6.

The first theorem's clock construction, compact reference-image proof, exact endpoint proofs, and final finite-sum conversion were compared mechanically with the existing finite sewing proof. The final theorem's body/left/right/intermediate fixed-cut conversion is byte-identical to the existing strict-cut proof after replacing the continuation-map projections and their endpoint fields by the explicitly supplied continuous maps and endpoint equations.

## Correct removal of the complementary-map confinement premise

The first theorem uses continuous labelled squares throughout. It requires a compact set containing each reference level image, but no range containment for the compared square w.

The sewn reference square V still lands in that compact set: every point of the sewn path is a point of one supplied reference level. The global small-distance comparison is between V and the reparametrized complementary square W. The accepted locally compact reference-homotopy theorem therefore applies with V as its first, compact reference argument and W as its second argument. Local compactness derives the larger compact neighborhood needed for the latter; no global image-containment assumption is hidden in the draft.

This use of LocallyCompactSpace M is explicit and appropriate. The statement does not claim that the old arbitrary-metric compact-two-map theorem has been weakened without that added target property.

## Orientation, labels, and complete paths

The new homotopy is V → W. The proof correctly reverses the resulting class equality before composing it with the original length-reparametrization equality and finite sewn-class additivity. Thus it proves class(w) = sum class(u_i) with the same signedSquareClass convention false/true as the established source.

Both lower and upper coefficient labels are preserved throughout. Every outer and intermediate chord is a complete map on ChordInterval. The endpoint arguments quantify over every transverse t; they do not reduce the boundary data to vertices or one sampled point. The fixed-column homotopy is applied in the correct V=W direction at each outer edge, and its values are then rewritten to the exact supplied output/input chord.

No analytic equation, holomorphicity, or smoothness of a complementary square is assumed. The finite source clocks only reparametrize its longitudinal coordinate and preserve the transverse coordinate.

## Physical-neck and strict-diagonal consumers

The second theorem invokes the already generic eventually_exists_finite_physical_sewn_clocks on continuous maps. Its body estimates, both outer tails, and every intervening neck remain full transverse-path estimates. Reference-level continuity supplies their own tails exactly as in the original construction.

The third theorem uses the existing common strict diagonal of OriginalLongitudinalCutReading. Its fixed-cut input is:
for each tolerance, all sufficiently large fixed cut radii have the required eventual reading.
It does not interchange that quantifier order with a simultaneous eventual bound for every radius. One strict selector is produced, with growing positive cuts, and the same original reference levels, centres, chords, and signed classes are retained. The explicit values at the compactified endpoints handle the s=0 and s=1 cases; the real-coordinate cases use the strict monotonicity of stripParameter.

## Import and acceptance scope

The draft explicitly imports the same defining signed-square, reparametrization, physical-cut, strip-end, and matching modules needed for the inherited proof terms. The new reference-homotopy theorem and generic fixed-cut definition are exposed public dependencies. Static review found no additional visibility requirement.

This is a genuine downstream adapter for continuous complements after surgery. It does not construct original parent-junction image bounds, simultaneous disjoint excisions, full forest recursion, moving-label collars, or the final class-conservation theorem. It does not apply the continuation PDE or maximality to a surgically modified map.

No repair is requested by this source review. No fresh compilation or recursive-axiom acceptance is claimed for this isolated draft. The main level-class-conservation action remains Open.
