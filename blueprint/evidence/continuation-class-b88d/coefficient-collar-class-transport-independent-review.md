# Independent source review: exact coefficient/collar transport

Status: source review passed; strict compilation and exhaustive executable auditing remain pending.

## Exact sources

- CoefficientCollarClassTransport.lean: 7e18b1514117b698b6fcb78e5f86ae842a5dfc5a (five public theorems and the complete end-correction definition).
- SignedSquareEndCorrection.lean: 67c8a899bcf2ba29f04e13bab8d820601d3ecdbf.
- MovingCoefficientClassInclusion.lean: b6b0344cefb875843724487d19e015d966cdff1f (independently reviewed by root).
- Concrete graph-label homotopy final source: 245aa5d2d34c6711de068039b0fe368bf897a3b7; prior full review346c26e20e57fd4863aaee25e3e722f1167d9338 and explicit-closure delta reviewa39680e13dc5a996209224b79935d54d89a02f3a.
- Existing original collar definitions/readouts: NativeContinuationBoundaryCollar, NativeContinuationBoundaryCollarSewing, NativeContinuationBoundaryCollarCore, and the imported actual collar representative interface.

## Actual collar homotopy

The interpolation parameter stays in the literal closed unit interval, starts at t and ends at (t+1)/2. Therefore the homotopy begins at the existing entire collared square and ends at the literal original square through the proved upper-half readback. The lower edge reads the existing collar at parameter tau, so its compact factors remain in the original moved support and its planar point is in the corresponding intermediate graph. Inclusion in the common coefficient label is supplied by the proved physical-profile containment. The upper edge is the original upper trace throughout.

No continuation equation, compact target, ambient shear preserving the upper brane, or endpoint-chain vanishing is asserted for this deformation.

## Integral signs and complete exterior paths

The cube calculation keeps both full end families. Its source comparison is slice1 = slice0 + end1 - end0. Contractibility is used for the source cube and its actual horizontal faces, followed by the literal labelled continuous-map pushforward. This yields precisely raw original class = inclusion(collared class) + full input-end correction - full output-end correction.

The endpoint correction is a full continuous square with the original coefficient labels. It is not declared zero. Equality of two corrections is derived from equality of the entire original slice and equality of its clock, using the exact endpoint-sewn path representation. In particular, agreement only at the chord endpoints would not suffice, and the source does not make that substitution.

## Comparison and finite chain

The subtraction theorem uses the original full input/output chord identities and both actual endpoint clock equalities. It cancels only the resulting equal correction squares. The equivalence of class equalities then uses the separately proved full PolygonClass inclusion injectivity, without assuming closed-end or zero-boundary representatives.

The finite nonempty chain has the actual ordered matching input(left)=output(right) and corresponding finish/start clock match. The sum decomposition keeps the last input correction and first output correction; intermediate terms cancel using the complete slice equality. The Fin(n+1) indexing also correctly covers a single component (n=0). Each component retains its own continuation datum, lower track, clock, and original square.

## Scope

This is an exact comparison of continuous representatives and integral classes in the actual coefficient labels. It is useful for transporting a later proved raw forest identity to the collared statement, but it does not itself supply that forest identity or eliminate unmatched outer correction terms. The full level-class-conservation action remains Open.

No mathematical or contract correction requested.
