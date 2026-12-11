# Actual selected cylindrical endpoint attachment

Status: **UNCOMPILED research source; independent review pending.**
Prepared 2026-12-11 UTC for action `continuation-maps--breaking-sliced-inverse` (#213).
No production file, selector, workflow, manifest, blueprint, or paper is changed.

## Exact result

The one public theorem is
`JainFirst.Pairwise.selected_cylindrical_originalDirectional_rightInverse`.
It fixes the original graph, retained height, end family `Q`, complete original
packet weight `δ`, buffered window `W`, stage `s`, and both parameters
`bEnd,bCyl`. Its profile is exactly the existing buffered outgoing profile,
or exactly the existing buffered incoming profile with `edge ∉ s`.

For an actual original strip `u`, it takes the already supplied
`MixedStageCobordismRelativeUniformStripFamily K` and the already supplied
weighted section `C` on **K's own tube and frame**. The original regularity
premise is `Surjective C.linearization`. It concludes, for every
`|α| ≤ δ), Fredholmness and a bounded right inverse of the literal
`stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol α)`,
where `P` is the same original trace-plane field.

There is no desired end inverse, directional Fredholm theorem, directional
right inverse, new spectral bound, frame-tail certificate, or selected
parameter among the inputs.

## What the existing selector already retains

The definition `OriginalPacketCylindricalWeight` at the pinned production
commit contains, in its sixth and seventh conjuncts:

- `EdgeMemberSpectralRateWeight` for every outgoing stage;
- the same property for every incoming stage with `edge ∉ s`.

Each property quantifies over **both original parameters and every full
member chord**. Its first conclusion is an admissible gap and
`EndSpectralRealization` for the actual datum, actual named lower/upper
branes, identity flow, and that very full chord. The candidate reads these
clauses; it does not apply a cap producer again.

The original initial selector
`select_originalPacket_at_completeCylindricalWeight` chooses the weight
after intersecting the actual-member and other original caps, and returns
this full certificate with the unchanged original packet. Thus no new
initial cap strengthening is needed for the noncompact spectral
attachment proved here. The weaker `OriginalLocalPacket` alone is not
silently upgraded to this stronger conclusion.

Separately, `JointWindowWeight` and `JointCountWindow` already provide
the existing uniform strip-family type at the same original member.
Its `profile` retains the exact physical frame, common area identity,
positive rate, full end readout, and matrix profile. The theorem uses those
fields of the supplied K. It never invokes `K.weighted` to choose a
replacement C. The old uniform-window rate/weight inequalities are neither
shrunk nor used as substitute end spectral gaps.

## Branes and full end chords

`lowerBrane` and `upperBrane` have exactly the model spaces, chart spaces,
models, carriers, atlases, and embeddings used by
`cobordismFixedBoundary_embeddingBrane` of the literal `lowerEmbedding`
and `upperEmbedding`. The two local equalities in the proof are equalities
of **whole BraneData records**, proved by their definitions. In particular,
`BraneData.tangent` and its equality transport in `TangentAt` are unchanged.
No claim equates tangents merely because two supports coincide.

The proof relabels only the endpoint-membership proofs of the existing
input/output Hamiltonian chords. Their whole continuous maps and their
Hamiltonian equations are reused literally. The original zero Hamiltonian
is derived by `retainedData_hamiltonian_zero`. Together with the original
strip's `atInput` and `atOutput` equations, it gives both constant end
faces and the endpoint readbacks required by the preceding theorem.

The lower and upper lifts are obtained in the original embeddings at
those same physical end points. This is not a choice of a new frame,
chart, brane, strip, or weight. Two spectral gaps are then read from
the retained complete-carrier certificate. All these choices, and the
single pair of actual bounded end symbols produced by the preceding
theorem, occur before the final universal slope quantifier.

## Whole-operator dependency

The candidate invokes the frozen theorem
`exists_cobordismFixedBoundary_originalSpectralDirectional_rightInverse`
at research commit
`59cbf50ddf89006ef07a3864a7d5fa43a5c29929`.
That predecessor is also uncompiled. Its actual limiting zeroth coefficient
is proved zero from the original zero-H section/tube identities, including
mixed derivatives. The present wrapper does not replace that argument
with an inference from constant chords.

The predecessor supplies actual same-potential scalar shifts, weight-zero
compact-core Fredholm assembly, and the dense-range directional gauge
argument from original weighted surjectivity. The present source uses
no weighted-translation isometry or invertible directional gauge.

## Exact scope in the nine paper constructors

The following map is pinned to
`NativeSelectedContinuationRegularityPaper.lean` at production commit
`916e927b6bdb9dde0f3dc155eb1594edf171711c`.

| Paper constructor | Original autonomous endpoint data | Scope of this candidate |
| --- | --- | --- |
| ordinary | Two ordinary stage members | Existing ordinary/all-stage route; not a new case here. |
| compactPhysical | Original compact physical height datum | Original physical spectral gap is retained, but this source does not construct the same-C Hamiltonian-normalized directional attachment. |
| compactFinal | Original compact final-frame datum | Identity-flow final spectral gap is retained; an attachment to that original compact section type remains separate. |
| ordinaryToIncoming | Ordinary stage member and compact physical datum at (s,false) | The word incoming here denotes the compact physical endpoint. It is not the noncompact incoming profile treated here. |
| incomingToOrdinary | The same compact physical endpoint and ordinary stage member | Same qualification. |
| selectedCompact | Q.data at the two selected original end parameters | Physical and final-frame member spectra are retained; same-C compact whole-operator attachment remains separate. |
| ordinaryToSelectedIncoming | Ordinary member and Q.data p (s,false) | Same compact physical qualification. |
| selectedIncomingToOrdinary | Q.data p (s,false) and ordinary member | Same compact physical qualification. |
| selectedMoving | The original retained cylindrical datum with outgoing/incoming boundary profiles | This candidate supplies the autonomous endpoint operators for either allowed profile, using the supplied K/C. It is not a new theorem about the central moving-boundary continuation operator. |

For the last row, production `NativeSelectedContinuationFredholmMovingSpectra`
already derives the exact endpoint profile/brane identities for both
orientations. Its proof uses whole-brane equalities and full chord-map
relabelling, consistent with this source. There is no new moving family or
choice of its member parameter here.

The compact-member certificate already includes both the physical-flow and
the final identity-flow spectra, with `compactMember_finalSpectral`
preserving the original gap and full chord. The remaining compact work is
an actual operator/section attachment. It is not evidence of a missing
spectral cap, and the physical nonzero-Hamiltonian operator must not be
fed into a zero-Hessian conclusion.

## Same-witness boundary and remaining obligations

This is a theorem about **any supplied K and C with the displayed common
tube/frame indices and the original onto property**. It does not prove
that an arbitrary previously chosen weaker regularity witness C is the
weighted member of an independently selected K. If a downstream selector
has erased that literal relationship, it must either retain it at the
initial construction or use an actual original-frame operator comparison.
Equality of weak and strong Classical.choose witnesses is not asserted.

The proof does not supply a kernel-rank bound, a phase column, uniform
norms of inverses over a strip carrier, completed patch/cut data, or the
final sliced inverse. Those remain separate original-data attachments.
The full action therefore remains Open.

## Source and API review

The author inspected the complete frozen predecessor and the production
selector, spectral, brane, family, chord, and paper-case definitions. Every
read production byte is pinned in PROVENANCE.json. The local structural
equalities and the implicit-instance elaboration have not been compiled;
their source-level justification is the exact shared record definitions
and original chart instances.

All proof-relevant user premises are declaration-local: hQ, hWeight,
hProfile, u, K, C, and original onto. K/C occur after the same let-bound
brane and trace proofs used by production JointCountWindow. There is no
section-only premise used merely in a proof body.

Source-written inventory: one public theorem, no public definitions,
no private helpers, and three anonymous local instances (the exponent,
the existing cylindrical atlas, and its manifold proof). This is not an
actual generated-declaration count or an exhaustive compiled axiom audit.

Owner: JainFirst/Pairwise/NativeSelectedCylindricalOriginalDirectional.lean
UTF-8 bytes: 9710; LF lines: 190.
SHA256: `e8a90273ccfbdbd5dd3388c2bbc8b0ded4461d7d9b0cde71e72fa20a44fe0cf6`.
Git blob: `d3ea2d652b4880418d6f262378d2d90e0350f897`.

No Lean process, cache mutation, fresh replay, or audit was run.
