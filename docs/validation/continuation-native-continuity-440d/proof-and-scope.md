# Proof and original action scope

## The statement being proved

Fix the frame family and coherent correction states already supplied by the
original continuation construction. For each breaking, its original domain is
the closed ray `[N, infinity)`. The desired map assigns to each neck the
literal restored map on the whole compactified square. The topology of the
target `ContinuousMap` is the compact-open topology.

The final theorem `paperRecoveryContinuity` applies to every supplied
`RetainedPaperFrames` value with its own equation-continuity certificate.
`continuousRetainedPaperRecoveryContinuity` specializes it to the exact
`continuousRetainedPaperFrames` value certified by the original producer.
Neither theorem identifies that value with the older arbitrary frame choice.

## Why the hypotheses are the original ones

The coherent-corrections action already requires local continuity of the
correction states after applying the inverse of their original source gauges.
It also requires that every state lie in the original coordinate region.
`SourceCoordinatesContinuous` and regional membership express these two
clauses directly. The new proof works for every state family satisfying those
clauses, so it applies in particular to the supplied coherent zeros. It does
not assert the existence of those zeros or replace that earlier obligation.

The original equation-continuity producer, PR #134 at
`ce64be11f681e2d7f4a14d503af8c8fc723df174`, retains continuity of the actual
physical background on the entire neck ray. Its `NativeTube` and genuine
source-reader results then prove continuity of the literal physical readout
on the full regional domain. The new `EquationAdapter` obtains that result
for any supplied original gauge with the same trace spaces. It does not
assume continuity of the chosen corrected maps.

The proof uses this full regional theorem instead of trying to place the
supplied corrections in a separately chosen local ball. It therefore keeps
the original threshold and every originally admitted neck, including `N`.

## The deduction

At a fixed base neck, pull the original state back through its original
weighted source equivalence. By the coherent-family clause these coordinates
are continuous at the base. Pair them with the neck parameter and evaluate
the producer's continuous regional readout. Applying a source equivalence to
its inverse recovers the exact original state, so the resulting physical map
is the original literal restored map.

The gauge neighborhood is open in the original parameter space. Continuity
at each base in these neighborhoods therefore gives continuity on the entire
original closed ray. This argument also applies at its initial endpoint.
The proof uses the whole compactified square, including both complete chord
faces and both boundary edges.

The compact and moving applications extract the background certificate from
the identical supplied frame family. The existential gauge used to obtain
that certificate is never identified with the coherent family's gauges: the
background statement is independent of it, and the evaluation theorem works
for the caller's own gauges.

## Coverage

`PaperRecoveryContinuity` and its proof have a separate checked branch for
each of the nine original paper constructors. Each branch quantifies over
every stored member and both breaking signs. The moving branch retains the
full physical target, original tracks and arbitrary original forward/backward
choice. The original state function, weight, frame at each neck, full endpoints,
phase and coordinate region are never selected again.

The original three prerequisite edges remain unchanged: coherent corrections,
equation continuity, and smooth recovery. Finite energy, the physical equation,
an inverse bound and a new native-strip premise are not added. The continuity
claim concerns the literal restored maps; the smooth-recovery predecessor
identifies those same maps as the intended recoveries.

## Review and validation boundary

Independent source review accepts this complete proposed implication and
finds no manuscript change necessary for this finite-neck continuity step.
Source review is separate from Lean compilation, actual-type and axiom audits,
artifact review, and final integration acceptance.

The primary contribution contains only this action's sources and evidence.
Because PR #134 is not yet on main, a separate validation tree may reference
its 57 existing immutable source blobs. Such a tree is a compiler input,
not an upstream merge or a blueprint acceptance. It must not be merged as a
substitute for the upstream owner's publication. No blocked raw archive is
republished by this contribution.
