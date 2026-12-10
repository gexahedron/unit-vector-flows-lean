# Completed equivalences between two charts of the same continuation component

**UNCOMPILED SOURCE CANDIDATE. No compiler, production edit, selector change,
manifest/controller change, or publication was performed.**

The extension is
`JainFirst/Pairwise/NativeSelectedContinuationReadoutCompletedEquiv.lean`.
It depends on the separately frozen readout-geometry package and the regional
analytic candidate. Their acceptance is not assumed to have occurred.

## Concrete result

`exists_readout_completedEquivalences_atNativeSolution` constructs:

- a bounded `StripFibreMap C.planes C'.planes` whose field is the exact finite
  readout expression at original states x and y;
- the reverse bounded fibre map with the readouts and states interchanged;
- a continuous linear equivalence between the literal weighted
  `StripW1p δ C.planes 4` and `StripW1p δ C'.planes 4` spaces;
- a continuous linear equivalence of the original `StripLp (E := E) 4` target.

The theorem identifies each forward and inverse continuous linear map with
the actual `sourceMap` or `targetMap` of the corresponding constructed fibre
map. Thus no unrelated existential equivalence or replacement completion is
introduced.

Its geometric/analytic inputs are:

1. the two retained `ChartReadoutGeometry` certificates on the exact C and C';
2. x and y in their original smooth cores;
3. both original maps equal the same native solution v at its actual family
   parameter a;
4. `ContinuationStripFullEndJets v δ` at the same original weight;
5. `0 ≤ δ`, as required by the existing source-equivalence theorem. The
   original admissible positive weight supplies this fact.

No coordinate-derivative, frame, inverse-frame, frame-jet, multiplier, or
completed-equivalence bound is assumed.

## How every required field is derived

The final theorem first applies `ChartReadoutGeometry.atNativeSolution` to
each exact chart/state pair, using that same v and its hEnd. This supplies the
two `RetainedReadoutAt` certificates with physical first-jet bounds at x and
y. It does not substitute either chart centre for these states.

`retainedReadoutFrameChange_memLp` then obtains:

- compact injective readout domains from each compact feature range and the
  actual state's strict original norm margin;
- feature smoothness and derivative bounds from each original coefficient
  background and its true jet identity;
- coordinate smoothness from the original smooth-core realization;
- exact physical-readout derivative bounds from the same represented maps.

It supplies those facts to `RegionalReadoutJets.readout_frameChange_memLp`.
That theorem derives coordinate first-derivative bounds internally and returns
closed-strip smoothness, the L∞ value bound, and the L∞ bound for the genuine
three-slot product-rule field.

`retainedReadoutFibreMap` fills all five fields of the production
`StripFibreMap` record. The first four are its actual finite expression and
those three derived analytic properties. `mapsPlanes` uses the previously
constructed lower and upper trace equivalences for the same physical map.
Calling the construction with the two inputs interchanged derives the reverse
map's bounds independently; no inverse bound is an input.

The actual geometric frame identity gives both pointwise inverse identities
on the closed strip. Restriction to the open-strip measure gives exactly the
two almost-everywhere identities consumed by the existing
`StripFibreMap.sourceEquiv` and `StripFibreMap.targetEquiv` constructors.

## The completion acts on the full original raw jet

`retainedReadoutSourceEquiv_ae` invokes the production
`stripFibreFieldTransport_ae` theorem. For the constructed field A, the source
map acts almost everywhere by

\[
(u,u_s,u_t)\longmapsto
\bigl(Au,\;Au_s+(\partial_s A)u,\;Au_t+(\partial_t A)u\bigr).
\]

Both derivative slots and their product-rule terms are retained in the
original weighted completion. This is not a value-only identity.

`retainedReadoutTargetEquiv_ae_frames` identifies the target action with the
literal geometric composition

\[
f(z)\longmapsto
\operatorname{frame}_{C',y,z}
  \bigl(\operatorname{frame}_{C,x,z}^{-1}f(z)\bigr).
\]

The source and target inverse statements follow by the same results with
charts, certificates, states, and the map equality interchanged.

## Exact scope and remaining proof

This compares **two retained charts of one whole continuation component**.
They share the original family, target, embedding, branes, weight, and whole
represented physical map. It does not compare a preglue with a component only
on a collar. A preglue is not automatically one of these zero-centred retained
regularity charts, and regional map agreement does not satisfy the theorem's
whole-map equality.

This extension does not identify either completed section derivative with a
conjugate derivative. The missing input for the existing completed conjugacy
machinery remains the genuine first-jet covariance identity, including every
product-rule and zeroth-order term. An actual invocation of
`stripJetOperator_intertwines_fibreMap` would need to prove that identity for
the literal continuation linearizations. No such identity is assumed or
claimed here.

The constructed continuous maps have finite operator norms for this fixed
pair. There is no claim of a common bound across all neck lengths, a vanishing
native operator defect, a parametrix, or the one-phase sliced inverse.
No Fredholm index is changed or inferred from mere equivalence existence.

## Import-header issue in the frozen constructors

Source inspection of pinned Lean 4.36 established that `/-! ... -/` is a
module-doc **command**, while the import header accepts only imports. The two
constructor candidates initially placed an UNCOMPILED module-doc block before
their remaining imports. Root has already changed those two early blocks to
ordinary `/- ... -/` comments and updated their provenance/diffs. This extension
did not edit any of the six frozen files. Its own module documentation follows
all imports.

## Validation status

Only source/API review, import-path checks, and input hashing were performed.
The file has no `sorry`, `admit`, or new axiom commands. Those checks are not
elaboration, kernel validation, exhaustive axiom auditing, or independent
acceptance. The actual source must still pass the normal fresh owned-root
gate and contract/evidence review before any result is marked formalized.
