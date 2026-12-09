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

The current hosted candidate is source
`e2d34d49e85ba37795b5ff025d9334c5fdcfef61`, based on main
`73f4a0321fc887a325089afa3ddfaa8488099619`.
[Run 48226490366](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48226490366),
attempt 1, is queued for its complete fresh check. The exact current ten-root
source inventory is recorded in `current-proof-checkpoint.json`.

Topology and the all-nine-case Main attachment compiled in earlier hosted
attempts. The repaired Consumer, successful fresh ten-root run, exhaustive
audit and independent complete-artifact review remain pending. Earlier failed
attempts and their full compiler diagnostics remain preserved; partial success
does not constitute acceptance.

The audit requires nine actual implementation origins and 23 public heads:
19 theorems and four definitions. Every originating declaration, including
private and generated declarations, is scanned recursively, with only
`propext`, `Classical.choice`, and `Quot.sound` permitted. Complete printed
types and raw expression trees, declaration kinds/origins/visibility, closed
types, fresh output companions and exact compiler/source provenance are checked.
Actual declaration counts remain unknown until successful execution and review.

A lossless audit-format repair removes generated indentation from both complete
type renderings. Independent exact-diff and primary-source reviews are saved in
`audit-format-source-review.json`, `audit-format-root-review.json`, and the
mathematical review. All nine implementation modules, every audit predicate,
the public inventory, independent checker and artifact bounds remain unchanged.
The complete outer console is saved separately with its original exit status.

Superseded own runs 48221304845 and 48224765847 received exact-ID/source-guarded
cancellation requests from
[controller run 48226743473](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48226743473).
The controller records the provider's accepted requests and observed states;
it does not assert immediate terminal cancellation. It selects no peer run.

The unchanged normal blueprint builder passed on this integrated source in
[run 48226490462](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48226490462).
This remains a baseline render with our action Open. The integration preserves
the peer disc-continuity proof, conditional collared area-degree result and its
dependency reroute. Its 193 disjoint path changes, source checks and exact patch
inventory are recorded in `integration-main-73f4a032.json` and the paired TSV.

No blueprint status promotion is made by these checkpoints. No moving-family
construction, relative homotopy, continuation index comparison, energy bound,
compactification, phase slice, disc gluing, or complete Jain conjecture proof
is claimed here.
