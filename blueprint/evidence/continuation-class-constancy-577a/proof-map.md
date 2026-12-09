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

Exact-source fresh compilation, exhaustive actual-origin/recursive-axiom audit,
and independent original-contract and evidence review are required. The audit
has nine implementation origins and 23 required public heads, including private
and generated declarations in its recursive axiom scan. These are source scopes;
actual compiler success and resulting declaration counts remain pending.

The exact proof source was saved at `647d8755a4e4811a06c4ddab0114c98cdc3bf9b8`;
hosted run `48206271986`, attempt 1, checks that source. The independent reviews
and executable artifact checker were saved at
`02ac70d0b21e670236168008ee17d8d07458c1be` without changing the Lean source.
No blueprint status promotion is made by these checkpoints. No moving family, relative
homotopy, continuation index, energy bound, compactification, phase slice or disc
gluing result is claimed. Any inherited family/label contract remains explicit.
