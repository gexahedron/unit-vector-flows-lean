# Same-recovery ordinary completed cutoff maps

**Status: UNCOMPILED RESEARCH SOURCE. Independent source review pending.**
No Lean or Lake process was run, no production source or contribution manifest was changed, and no compiler acceptance is claimed. This checkpoint was authored and preserved through the GitHub connector while the workspace was offline.

## What the two theorems construct

`exists_negative_originalOrdinary_cutoff_maps` and
`exists_positive_originalOrdinary_cutoff_maps` construct actual production
`StripFibreMap` values in both directions, using the literal retained ordinary
chart C, the same initial recovery Q, and the actual preglue member W of the
original frame family T. They retain the original weight δ, original tube
radius, original boundary planes, and actual changing finite readout frames.

For negative breaking the ordinary planes on the common source are
`C.planes side (s + R)`; for positive breaking they are
`C.planes side (s - R)`. The finite readout fields use the original shifts
+R and −R respectively. The forward map is the actual off-centre ordinary
to preglue field multiplied by the original exact-central layout's ordinary
guard. The reverse map is the actual preglue to off-centre ordinary field
multiplied by that layout's ordinary weight.

One positive constant B is chosen before every sufficiently large neck R
and every admissibility proof. With
`k(R) = 64 * cutoffDerivativeBound / R`, each constructed field has value
norm at most B and full source derivative norm at most B + k(R)B. The
actual completed maps therefore satisfy

- source-map norm at original weight δ and exponent 4 at most
  `B * (2 + cutoffDerivativeBound)`;
- target-map norm at exponent 4 at most B.

The production source-map theorem uses the full three-slot
`stripFibreJetField`, including both derivatives of the changing frame.
No constant-frame approximation is used. The forward and reverse values
also satisfy the pointwise composition identity equal to the ordinary
scalar weight times the identity on the entire closed strip. This is the
ordinary summand needed by production `FibrePartition`.

## Where the estimates come from

The original fixed-coefficient finite-readout estimate first supplies one
auxiliary estimation radius and one frame constant before any W, source
shift, or displacement field. This auxiliary compact estimation radius
does not change C.tube.radius.

The original matched end jets and full exact collar supply the whole-half-strip
ambient first-jet estimate, with a rate strictly greater than δ. Applying the
retained regional derivative estimate of the SAME Q gives a bound by
`Brec * Bambient * exp(-rate * R / 4)` for the coordinate value plus its full
source derivative. Increasing only the eventual neck threshold makes this
smaller than the finite-readout estimation radius and 1. Both actual readout
fields then have their value-plus-derivative norm bounded by twice the fixed
frame constant.

The open patches are the literal half-planes s < −R/4 and s > R/4. The
closed supports of the ordinary guard and weight lie strictly inside these
patches by the frozen exact-central cutoff geometry. Only the intersection
with the closed strip needs geometric smoothness or ambient smallness.
No ambient estimate outside the strip is requested or assumed.

Closed-strip smoothness and the actual inverse identity come from the retained
global Q certificate through the frozen local recovery theorem. Both
boundary-plane maps come from the frozen whole-half-strip boundary theorem
for the SAME Q and the original `BreakingBoundaryTraces T` certificate.
Production `exists_stripFibreMap_cutoff_uniform` then constructs the maps.

## Exact retained inputs and selection boundary

The theorem takes the original CompletedPhysicalSection C and the SAME
ρ, U, Q, Brec, ε together with their retained certificates: positive ambient
and trace radii; openness of U and containment of the original feature range;
smoothness of Q; original-radius global physical recovery; the original
regional full first-jet recovery bound; and the one trace radius for both
entire original boundary edges. These are the projections supplied together
by `exists_originalOrdinary_regionalRecovery_withTrace` at its single initial
choice. The present theorems make no new selection of Q or C.

The other inputs are the actual original negative or positive frame family,
its existing two-sided boundary-trace certificate, the original endpoint
rate supplier, and the original full exact collar. Neither a desired frame
bound nor a desired coefficient or operator estimate is an input. There is
no global preglue zero-residual assumption and no replacement chart.

The proof does not strengthen an arbitrary previously chosen weak Q, and it
does not identify Classical.choose applied to different existential statements.
A client must obtain the stronger initial tuple once and retain its fields.

## Scope and remaining work

These are genuine completed cutoff maps on the common source coordinate,
with shifted ordinary plane fields and the original numerical weight δ.
The result does not assert a weighted translation isometry from the original
ordinary component's source. That actual shifted source attachment and its
variable-weight defect remain separate. The central cutoff summand, full
coefficient/residual comparison, two-sided gluing estimates, and final sliced
inverse are not proved here. The original ordinary index/translation kernel
and phase are unchanged and are not replaced by an index-zero assumption.

The concrete target is the existing sphere-product ordinary chart. This does
not by itself instantiate a different selected moving-boundary product model.

The source depends on frozen research modules, including the local recovery
and boundary-frame chain. The original ordinary Recovery owner has recent
hosted elaboration diagnostics; its separately reviewed qualification repair
has not yet been propagated into these historical research ancestors.
A subsequent hosted recovery run also reports unresolved local-model/type-binder
identifiers (Unknown constant E) under explicitly written Iₛ/Pt/σ notation.
The current draft uses that explicit spelling; whether those declaration
binders require a further hygiene repair remains under source diagnosis.
This checkpoint does not infer their compiler acceptance. Any such repair,
and any later correction to this owner, must be a separate exact revision.

## Source identity

Logical owner: `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCutoffMaps.lean`

SHA256: `c488e3d6a5f7d4e49fee761dfdfbee2a7ce28a69f11daa7695f2840171ef6b14`

UTF-8 bytes: 30799; lines: 512.

Two public theorems and two private helpers are source-written. No generated
declaration-count claim is made. The immutable parent checkpoint is
`93057c0d0371592c10fc9819a2b5505d64815575`.
