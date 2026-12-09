# Independent original-contract source review

## Scope and result

Reviewed by the independent `phase_design` subagent of session
`6c82d078fe7b`, 9 December 2026. Target action:
`cylindrical-comparison--autonomous-continuation-weights`.

The five preexisting implementation modules under
`JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/` pass this
source-level review of the original mathematical contract. They preserve the
literal original map, ordered complete chord paths, original autonomous
datum, actual lower-label inclusion, signed integral class, installed common
evaluation, and inverse-circulation sign. Their hypotheses do not assume the
target class or weight equality and do not require finite counts, isolation,
or a replacement selection.

This is a source review, not compiler or artifact acceptance. Fresh strict
compilation of all designated roots, the exhaustive audit, and independent
verification of the actual build evidence remain required. No blueprint
promotion follows from this document alone.

## Original contract

For every proper stage and every native strip of the selected cylindrical
member between complete chords over either test curve, its weight after
`Strip.toContinuation` must equal the weight used by the native weighted
strip matrix of that same member. The lower class must enter the common
coefficient label through the original inclusion; both sides must use the
same coefficient units and already installed common evaluation. The result
does not need finite continuation counts or independently normalized end
characters.

The implementation proves the coefficient identity for arbitrary strip data
on the stated original geometric labels, then specializes it to
`retainedData hQ W p s b` and both profiles of
`NativeCylindricalAdmissible.bufferedWindow W`. The specialization covers all
stages and therefore includes every proper stage required by the node.

## Source findings

### Upper support presentation

`UpperTransport.lean` defines `retagUpperChord` and `retagUpperStrip` by
changing only membership proofs using an equality of upper supports.
`retagUpperChord_val` and `retagUpperStrip_map` are literal readbacks. The
strip constructor copies its original equation, smoothness and finite-energy
proofs, and both endpoint paths. The original Hamiltonian datum is unchanged.

### Actual continuation view

`View.lean` applies the preexisting `endpointStripCoefficientView` to the
same upper-retagged strip. The equality
`(upperBrane_support edge hR s).symm` has the correct direction: from the
original `cobordismFixedBoundaryUpper` presentation to the native brane's
support. The lower enlargement is precisely
`physicalProfile_subset_movingCoefficientLower`; no physical boundary
condition is replaced in the source solution.

`autonomousCoefficientView_map` and
`autonomousCoefficientView_readback` preserve the compactified square and
both full paths, with output at `chordStart` and input at `chordFinish`.
`endpointStripCoefficientView` itself invokes `u.toContinuation`, so this is
the required autonomous embedding, followed only by coefficient support
readout.

### Signed class naturality

`Class.lean` proves
`autonomousCoefficientClass_eq_movingClassMap` using the existing
`signedSquareClass_map` theorem. The ambient map is the identity and the two
labels remain `false` and `true`. The map on classes widens only the actual
lower support. The upper-support cast is reconciled with
`installedMovingCoefficientClass_readback`; its helper transports only equal
label and square presentations, and closes by equality elimination.

The original two triangle signs and boundary-side signs are kept. There is
no equality assumption on the target classes, no constant-chord assumption,
and no passage to a separately chosen representative or cap.

### Common evaluation and sign

`Evaluation.lean` evaluates that class equality with the same
`cylindricalPolygonDegrees` appearing in
`NativeCylindricalBroken.Characters.movingEvaluation`. Its
`movingCoefficientHeightImage` is definitionally the same
`chordTimeOneHomeomorph` of `originalHeightData ... (∅, false)` used by
`CylindricalEndBlocks.Characters.retainedMovingWeight`.

`installedClassWeight` uses the negative of that evaluation, then the same
`circulationCharacter f`. This agrees with the existing
`movingExponent := -movingEvaluation`; no inverse or orientation is lost.
The final equality in `autonomousContinuationWeight_eq_movingWeight` is a
definitional identification only after the nontrivial signed-class
naturality theorem is applied. It is not a definition of the two weights to
be equal.

### Actual selected member and both curves

`Retained.lean` states the outgoing and incoming results for the unchanged
`retainedData hQ W p s b`. Both profiles come from the buffered window used
by the actual end-block construction, not from an unbuffered replacement.
The coefficient field and each original edge unit are shared, and neither
profile selects new data.

`CylindricalEndBlocks/Characters.lean` defines
`retainedMovingWeight` as this same `movingWeight` with exactly the original
height image and homotopy. `CylindricalEndBlocks/Main.lean` uses that named
weight in its outgoing and incoming `weightedDifferential`/`weightedMatrix`
carriers. The new additive `AutonomousContinuationWeights/Matrix.lean`
attachment exposes this existing matrix interface explicitly. Its initial
six-head source was also independently inspected: the generic and two
retained strip equalities name the original `retainedMovingWeight`; the new
`nativeContinuationModuliWeight` descends actual representative weights by
`Quotient.lift` through the original `stripTranslation` relation, using the
existing `Strip.polygonClass_eq_of_stripTranslation`. Its representative
readback is definitional, and its quotient equality follows by quotient
induction. Thus every point of the actual native moduli has the same
coefficient, including the isolated and index-one matrix carriers. This does
not assert a new finiteness or counting theorem. Later source changes and the
actual build evidence remain subject to final review.

## Independent expanded consumers

The independent review added
`JainFirst/Unconditional/AutonomousContinuationWeights/Consumer.lean`, with
two explicit theorem statements:

- `Consumer.original_retained_outgoing_weight`;
- `Consumer.original_retained_incoming_weight`.

Each names the original retained member, the corresponding buffered test
curve, every complete input/output path, and the actual
`CylindricalEndBlocks.retainedMovingWeight`. Each also reads the coefficient
view's map back as `u.toContinuation.map`. There is no index, regularity,
nonstationarity, isolation, finite-carrier or target-equality hypothesis.
The consumers use the preserved implementation directly, independently of
the new matrix wrapper. These consumers require fresh compiler checking.

## Reviewed source identity

The checkout HEAD at this review was
`c952a73b297e3bfbe27fb8a72f28eb74abba758b`. The five existing implementation
files were reviewed without modification. Their SHA-256 values are:

| File in `CylindricalAutonomousContinuationWeights/` | SHA-256 |
| --- | --- |
| `UpperTransport.lean` | `2f3aa905008236cf9ed8a8e9431b10e059a4066a7457d7fafae2fd0d79f845ef` |
| `View.lean` | `822cf69e10c15fa85f5e50c0edbcf331a83a1c5e744bbddc001d417d88e65788` |
| `Class.lean` | `e805d9570f2559efcf17916718ce3225d55ac9de1bf674c96b39e1fe4b9b05ba` |
| `Evaluation.lean` | `e208f61685974c3257427b826f22b148961919f3fb643e20b393dd3cc6102c2a` |
| `Retained.lean` | `bf2744611c890e755091494d86c31a7bc1698235db6f1658f2a58694683fa08b` |

No manuscript amendment is indicated by this coefficient/class review.
This contribution proves a same-map coefficient identity; it does not
construct continuation counts, compactifications, or chain-map identities.
