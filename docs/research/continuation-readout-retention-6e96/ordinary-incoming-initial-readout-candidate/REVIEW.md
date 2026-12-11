# Initial readout retention: ordinary-to-incoming

**Status: uncompiled research proposal; independent source review and hosted compiler acceptance pending.** This is one concrete initial-selection branch of action #213, continuation-maps--breaking-sliced-inverse. It is separate from the four-owner compact directional bundle.

## Outcome and scope

The new owner supplies readout geometry from the actual compact chart constructor before Sard selection for the original ordinary-to-incoming family. It then retains that certificate with the same chart and arbitrary represented state in every resulting regularity witness. The final corollary derives every spectrum, end-jet and finiteness input from the original packet weight.

No desired directional Fredholm or right-inverse property is an input or a conclusion of this module. The ordinary and cylindrical axes, the family K, its parameter variable, both full endpoint paths, the original weight, branes, original chart radius and regularity tuple are preserved. No new parameter-selection call is made.

The source is `JainFirst/Pairwise/NativeSelectedContinuationOrdinaryToIncomingReadoutSelection.lean`: 20528 bytes, 373 LF lines, SHA256 4af8a3dae322ee79feff057b1bca9b6f470b182aff63d9240342106b16a267d0, Git blob 14ad1165813308630b8163af01261ff57a058efa.

## Exact production inputs

The inspected main snapshot is [296399ffdbcb2ce08c22402f3445d361d966273c](https://github.com/gexahedron/unit-vector-flows-lean/commit/296399ffdbcb2ce08c22402f3445d361d966273c). All eight unique direct imports are production modules in that snapshot. The source does not import any historical research wrapper.

The relevant existing construction is:
- `exists_actualCompactContinuation_regularChart_withReadoutGeometry` constructs one actual chart C together with `Nonempty (ChartReadoutGeometry incl C)`.
- `residual_nativeRegularAtWithChart_of_retainedCharts` performs the property-preserving local Sard and countable-cover construction.
- `NativeRegularAtWithChart` stores geometry inside the existential for that same C and retains its original x with all seven regularity facts.

The finite readout geometry is created by the literal withGeometry constructor tuple inside the production compact factory. This proposal never obtains a weaker C and then asks for geometry on it.

## Mathematical route

### 1. Full named-brane conversion at the initial constructor

The private `ordinaryIncoming_initial_namedChart` is the entire historical f969 named-brane strong-chart theorem, with only its theorem name and visibility changed. It uses complete BraneData equalities obtained from each actual smooth embedding, including carrier/model/embedding/tangent fields; it does not infer equality of tangent spaces merely from equality of supports.

Chord and strip casts change only the boundary membership proofs. Their full maps, endpoint paths, smoothness, equation and finite energy remain the same. The original spectra and all-parameter end jets are cast to those exact embeddings and passed to the production compact factory. The resulting existential is rewritten back to the named branes with its geometry still attached to its literal C.

### 2. Concrete ordinary-to-incoming chart before Sard

`exists_ordinaryToIncoming_initialReadoutChart` applies this construction to the actual graph vertex brane and incoming trace-end brane.

The positive/input end is the original cylindrical chord; its spectrum and admissible weight are the original hCyl projection. The negative/output end is the original ordinary-stage chord; its spectrum and the same weight come from `ordinaryCompactSpectra_at_retainedWeight`. The endpoint order is the same as the original production theorem. No Hamiltonian is replaced by zero.

The complete incoming brane record equals the ordinary stage brane. The production private spectral cast is reused through a direct `import all` of its actual owner. `ordinaryToCylindricalContinuationEndJets` provides the full closed-strip/end jets for every parameter and every actual strip of the same fixed family. Both true Lagrangian embeddings are supplied by their production validity theorems.

At this pre-Sard construction step, C.centreParameter = b and C.centre.map = u.map. This does not become a zero-state claim about every final Sard witness.

### 3. Property-preserving Sard and all original endpoints

`OrdinaryToIncomingFamilyRegularWithReadout` is byte-identical to the ordinary-to-incoming predicate in the historical f969 draft. The residual theorem uses the original finite cylindrical carrier and finite mixed ordinary carrier. For each endpoint pair it feeds the concrete certified chart factory into property-preserving Sard.

The final represented state x may be off-centre, and C.centreParameter need not equal the current parameter b. The retained facts are exactly:
1. (x,b) belongs to C.stateDomain;
2. x belongs to C.tube.core;
3. C.tube.map x = u.map;
4. C.sectionMap (x,b) = 0;
5. the actual state derivative at x,b is Fredholm;
6. its index equals C.stateLinearization.index;
7. that same derivative is surjective.

The explicit `exists_originalWitness` theorem unpacks C, its geometry and x once and returns this entire tuple. The forgetful theorem removes only the geometry property; it retains the identical C/x tuple.

### 4. Actual original packet

`residual_paperOrdinaryToIncoming_regularWithReadout` uses the same hEndpoints, hOrd and hCyl projections as the existing production `residual_paperContinuation_regular` ordinary-to-incoming branch. It keeps the original EndMembers certificate hQ and family K. No cap or target regularity property is supplied as an extra hypothesis.

Both proof-only hypotheses hOrd/hCyl, and hQ where needed, are explicitly retained with declaration-local `include ... in`. The original packet hypothesis is a declaration-local theorem argument. Ambient family/model binders are explicit, avoiding the previously diagnosed captured-model-alias pattern.

## What remains

There is no missing geometric supplier for this first initial readout-selection branch at the source-mathematical level. The implementation and its new calls still need independent review, exact audit, and compilation.

The existing current-main PaperFamilyRegular predicate is weak. This module does not upgrade an already chosen parameter or an already chosen weak C/x. An upstream INITIAL common selection must include this stronger residual condition before its one common parameter is chosen. Its forgetful projection can then feed the original consumers at that same parameter. The historical all-nine stronger Paper wrapper provides the broader design, but is not imported, promoted or proved by this one-branch package.

This source does not finish the other eight family adapters, the selected-moving directional attachment, uniform inverse bounds, phase compatibility, or the final sliced inverse. It does not identify an independently chosen weak witness with this strong witness.

## Verification performed

- Read the full new source; retrieved and pinned complete bytes of thirteen primary production inputs listed in PROVENANCE.json, and inspected the constructor, Sard, regularity and used supplier contracts.
- Reproduced the entire historical named-chart theorem after reversing only private visibility/name; reproduced the historical strong predicate exactly.
- Checked the production spectrum/brane cast, all-parameter jet and endpoint-finiteness call shapes and the complete original NativeRegularAt tuple.
- Checked explicit retention of proof-only section hypotheses and original parameter/endpoint order.
- Verified a unique proposed production filename and research branch were absent before publication.

No Lean/Lake/compiler, workflow, production source, manifest, selected datum, blueprint or paper change was made. Source-written counts in SOURCE-INVENTORY.json are not generated-declaration or actual-origin acceptance evidence.
