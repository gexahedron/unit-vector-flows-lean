# Original continuation class local constancy

Action: `transverse-test-image--continuation-class-local-constancy`.
Claim: main commit `e274897950f76d1e57f993b87563962488af3a21`.

## Original contract

The complete original node is preserved in `original-action.json`. For every
required continuation problem, with both full chord paths fixed, the original
labelled class is locally constant on the native index-one fibre. The stronger
target here is local constancy on the entire regular native fibre, followed by
restriction to its original index-one subspace. Neither the index-one carrier
nor the derivative is replaced.

## Existing geometric proof retained unchanged

Six tracked modules under `ContinuationNativeClassLocalConstancy` already supply
the actual geometric construction. Their exact baseline bytes are recorded in
`source-provenance.json`; they are existing contributions, not new proofs by this
attachment. The unused alternative `NativeNeighborhood` and the two coefficient
evaluation corollaries are not part of this action's implementation roots.

1. `Radial`: the original weighted tube region contains every radial state,
   and the literal physical tube gives a continuous compactified-square homotopy.
2. `Class`: this homotopy retains both labelled sides and the complete chord
   paths, hence preserves the original signed integral class before evaluation.
3. `RegularWitnessRegion`: the same retained zero homeomorphism transfers the
   same tube region to an open neighbourhood in the native compact-open topology.
4. `RegularWitnessClass`: every represented regular native solution has that
   class neighbourhood, even away from the original centre of its retained chart.
5. `RegularWitnessReadback`: the class is literally `ContinuationStrip.polygonClass`
   for fixed supports, and literally the coefficient view for moving supports.
6. `RegularWitnessMoving`: the latter is the installed
   `retainedK_coefficientClass` for both original moving directions, with the
   same datum, full endpoints, coefficient labels and original parameter.

## New attachment

The new `ContinuationClassLocalConstancy` modules will give the native-topology
local-constancy statement and attach it to all nine existing `PaperContinuation`
constructors through their existing `PaperFamilyRegular` witness. The same
regular parameter is used throughout. An independent consumer will retain the
actual class and complete endpoints explicitly.

## Verification and limits

Exact-source fresh compilation, exhaustive actual-origin/recursive-axiom audit,
and independent original-contract and evidence review are required. No blueprint
status promotion is made by this source checkpoint. No moving family, relative
homotopy, continuation index, energy bound, compactification, phase slice or disc
gluing result is claimed. Any inherited family/label contract remains explicit.
