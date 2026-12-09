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

`Topology.lean` states local constancy in the topology induced by the original
compactified map and restricts it continuously to the original native subfibres.
`Main.lean` attaches this result to all nine existing `PaperContinuation`
constructors through their existing `PaperFamilyRegular` witness, retaining the
same datum, weight, auxiliary parameter and complete chord paths. Its moving
case uses the literal installed `retainedK_coefficientClass` in both directions.

The independently authored `Consumer.lean` supplies the exact represented-state
index-one restriction, with the original retained Fredholm derivative and all
regularity-witness clauses. Its common-parameter theorem calls the original
selector once and keeps that one output parameter for both regularity and class
constancy. The moving consumer fixes the original feature space and branes,
and exposes literal map, full-end and physical-density readbacks.

The source-bound independent mathematical review is recorded in
`mathematical-review.md`; it reports no manuscript mismatch. The reviewed
dependency correction in `dependency-review.md` replaces the broader relative
moving-label prerequisite by the accepted regular-parameter selection actually
used here. It preserves the original statement and assumptions and the final
theorem's complete ancestor set. The original action is now Formalized. The dependency correction preserves the final theorem's complete ancestor set; all 164 distinct upstream actions used by this proof are Formalized.

## Verification and limits

The exact proof source is `0318bed02034cb3b7c20ec554aa084f38de1c51f`,
checked against `240b0bb997acdbdce7fed7211309aca7506bc1e6`.
[Fresh run 48230401036](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48230401036),
attempt 1, passed all ten roots under Lean 4.36.0 with warnings treated as errors.
The complete packet was independently accepted by
[review run 48235105906](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48235105906)
at receiver source `5513b5df46ff17197eba5e112dcd8e95338b6f2c`.

[Accepted evidence](accepted/README.md) preserves the complete original provider
ZIP, manifest, compiler receipts, full inherited-import inventory, original
authority records and entire Audit transcript. The original ZIP has 17,039,566
bytes and SHA256 `1dd27617d9ad477759151e04dd7489debd627b67b5e53125881219b0c40dd743`.
Its 95-file inventory totals 686,993,178 bytes. All 60 fresh output companions,
356 imported-artifact hash entries and 18 actual freshly produced owned import
relationships were checked. The compatible dependency cache was verified and
reused, then saved for subsequent work.

The exhaustive audit covers 236 actual originating declarations across nine
implementation modules: 150 private and 86 exported. Its 23 required public
heads are nineteen theorems and four definitions. Eight public theorems come
from the six reused geometric modules; the new attachment contributes eleven
theorems and four definitions. Generated and private declarations are included
recursively, with exactly `propext`, `Classical.choice`, and `Quot.sound`.
Every required declaration's complete printed and raw type, origin, visibility,
kind and closure are checked.

The independent checker initially rejected valid universe-list representations
and exceeded its old token allowance. The source-reviewed repair uses typed
streaming traversal and exact comma boundaries, retaining every constructor,
binder, free-variable, metavariable and full-input check. Its separate actual
validation passed 51 focused cases and all 23 complete types. Both original
audit passes agree on every originating declaration. The largest type retains
all 232,998,365 bytes, 37,505,227 tokens and 7,563,093 expression nodes. The full
packet then passed the same repaired checker. No Lean theorem or mathematical
hypothesis changed for this repair.

The accepted original packet remains unchanged. The additional full Audit
publication copy uses deterministic gzip and passed complete byte-for-byte
round-trip validation. Earlier failed compiler, packaging and parser attempts
remain recorded as historical diagnostics; none is represented as acceptance.

## Paper correspondence and dependencies

The [source-bound mathematical review](mathematical-review.md) accepts the
original contract. The [endpoint-convention review](endpoint-convention-review.md)
records that the manuscript's negative end x is Lean's output at chordStart,
and its positive end y is input at chordFinish. Thus the existing signed
boundary is e_input - e_output = e_y - e_x. Full parametrized paths, signed
integral labels and the physical moving equation are retained. No manuscript
amendment is needed for this action.

The four direct prerequisites are native-local-zeros, signed-classes,
native-labelled-square and continuation-regularity. They and all 164 distinct
upstream actions used by this proof are already Formalized. The fixed-K
coefficient inclusion is supplied by existing accepted geometry. The broader
relative K/H_tau label-family construction retains its separate Open status.
The original action statement and assumptions are unchanged.

The local dependency correction requires one target-node move and five incident
route adjustments. Its exact 25 JSON edits preserve all 790 other node subtrees,
all 2332 other edge subtrees, visual areas, panels and viewport. Four existing
underpassing routes are recorded honestly in the preparation diagnostics. No
crossing-free global layout or whole-project Lean compilation is claimed.

This action does not establish continuation counts, weighted count identities,
relative-family construction, geometric index comparison, an energy bound,
compactification, phase slices, disc gluing, or the full Jain conjecture.
Those obligations keep their individual statuses.
