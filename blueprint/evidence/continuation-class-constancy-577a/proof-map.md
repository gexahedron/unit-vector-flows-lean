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
`mathematical-review.md`; it reports no manuscript mismatch. The prospective
dependency correction in `dependency-review.md` replaces the broader relative
moving-label prerequisite by the accepted regular-parameter selection actually
used here. It preserves the original statement and assumptions and the final
theorem's complete ancestor set. No graph or status change has yet been made.

## Verification and limits

The exact ten-root hosted proof source is
`0318bed02034cb3b7c20ec554aa084f38de1c51f`, checked against main
`240b0bb997acdbdce7fed7211309aca7506bc1e6`.
[Run 48230401036](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48230401036),
attempt 1, completed successfully: incremental dependency checks, all ten fresh
roots, exhaustive Audit, complete evidence packaging, original artifact upload,
compatible cache save and portable checkpoint upload all passed. The exact
source inventory is recorded in `current-proof-checkpoint.json`. All nine
implementation sources are unchanged from the independently reviewed proof.
Earlier unsuccessful attempts remain preserved as historical diagnostics.

The complete original proof ZIP is artifact `16250272247`, 17,039,566 bytes,
SHA256 `1dd27617d9ad477759151e04dd7489debd627b67b5e53125881219b0c40dd743`.
Its measured 95-file uncompressed inventory is 686,993,178 bytes, including the
entire fresh-driver and Audit transcripts. The scoped exporter storage bound
was explicitly reviewed and enlarged to 2 GiB without changing source,
compiler, receipt, companion, audit or compressed-size checks. The exact
official run, job log, inventory and artifact metadata are saved under
`run10-success/`. This compiler success is not yet independent acceptance.

The original independent checker was then exercised on all 23 distinct full
public type rows in the authenticated run9 console. Three types passed, fifteen
exposed its incorrect parsing of comma-delimited bare universe constructor
applications, and five exceeded its two-million-token resource bound. The
largest complete type has 232,998,365 bytes and 37,505,227 nonwhitespace tokens.
The primary Lean 4.36 sources confirm the universe-list grammar error.
`original-parser-diagnostic/` preserves the complete diagnostic job log and
measured per-type results. A strictly validating streaming parser is being
implemented and independently reviewed. No type, constructor check, binder
check, closed-type condition or original proof evidence will be omitted.

The exhaustive Audit covers nine actual implementation origins and 23 public
heads: nineteen theorems and four definitions. Every originating declaration,
including private and generated declarations, is scanned recursively, with only
`propext`, `Classical.choice`, and `Quot.sound` permitted. It retains complete
printed and raw types, declaration kinds/origins/visibility, closed types,
fresh output companions and exact compiler/source provenance. Final reviewed
declaration counts await independent complete-packet acceptance.

The earlier lossless Audit-format repair removes generated indentation from
both complete type renderings. Its exact-diff and primary-source reviews are
saved in `audit-format-source-review.json`, `audit-format-root-review.json`,
and the mathematical review. Superseded own runs 48221304845 and 48224765847
were retired by the exact-ID/source-guarded controller run 48226743473. No peer
run was selected. Compatible dependency artifacts were reused; run10 restored
the verified run9 cache and produced another reusable checkpoint.

The unchanged normal blueprint builder passed the integrated baseline in
[run 48226490462](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48226490462).
The baseline leaves this action Open. Main integrations preserve all peer
sources, claims, the disc-continuity proof, conditional collared area-degree
result and edge1615 reroute. Their exact disjoint path inventories are saved in
the `integration-main-73f4a032` and `integration-main-240b0bb9` records.

No blueprint status promotion is made by this checkpoint. No moving-family
construction, relative homotopy, continuation index comparison, energy bound,
compactification, phase slice, disc gluing, or complete Jain conjecture proof
is claimed here.
