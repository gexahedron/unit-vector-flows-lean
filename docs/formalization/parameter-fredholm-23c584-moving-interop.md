# Moving section witness compatibility for issue #249

## Merged parameter-section API

The merged parameter-section API is
`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt`
in `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean`.
It existentially packages a retained reference `C`, a section `Ψ`, its state
derivative `L`, and its complete parameter column `Bparam`. Its body includes
joint smoothness, the central zero, both derivative identities, native state
and parameter formulas, smooth-core realization, exact core-zero equivalence,
and the completed weak equation.

`MovingAttachment.lean` introduces `RetainedMovingNativeSectionFor`, the same
body with these four witnesses fixed explicitly. The stronger
`RetainedMovingNativeFredholmSectionAt` keeps `C,G,F,hG,hF,hGn,hFn` together,
defines `Ψ` and `L` literally from these fields, and carries that native body
together with state and state-plus-neck Fredholmness.

The theorem `exists_retainedMovingNativeSection_fredholm` obtains this complete
packet from the original outgoing/incoming `EdgeMemberSpectralRateWeight`
certificates. It derives the remaining native clauses using the existing
`moving_stateDerivative_native` and gauge-section core/weak-zero theorems
for the same retained coefficients. The forgetful theorem
`retainedMovingNativeSection_of_fredholmConstruction` passes the exact
`C,Ψ,L,Bparam` witnesses to the merged API. It performs no second selection.

There is deliberately no assertion that a separately eliminated existential
reference from an unrelated earlier constructor is equal to this reference.
Downstream reasoning must retain one selected packet and project both its
native-section and Fredholm conclusions.

## The literal active regular-member factory

Main `188fe6093c418124f56034e20da6e59f71b024e6` adds
`retainedMovingSection_at_regularMember`, a concrete choice through
`select_retainedStageSection`. Merely projecting an independent Fredholm
existential would not prove Fredholmness for that particular section.

The active-factory integration at
`4fdd583e8d07444218f0eb6cfe0c181f5f332ba2` enriches the existing
`NativeSectionChosen` by `stateFredholm`. All previous native fields,
selectors and theorem names remain. The identity branch transports the
original cylindrical certificate's Fredholm proof through the exact
`L = C.linearization` already used for onto-ness. The generic branch
uses the actual relative Fredholm reference, passes that same reference
to the prescribed-reference section producer, and identifies the two
state operators by their identical native formulas on the same completion.
Both in-repository record constructors fill the field.

The new theorem
`retainedMovingSection_at_regularMember_fredholm_and_identity` states
state Fredholmness, state-plus-real-neck Fredholmness, and identity-face
surjectivity for the literal `P.sectionMap` of that existing active
selector. Both Hilbert coordinates stay fixed in the neck derivative.
The conclusion retains the full original factory inputs and adds no
target Fredholm or compatibility premise.

This resolves the active-factory attachment separately from the earlier
existential projection. It still makes no equality claim about an arbitrary
independently selected reference. The exhaustive three-module audit prints
the enriched constructor and actual selector types and definition bodies.

## Exact coefficient-packet compatibility with the parallel #209 consumer

The immutable reviewed source is commit
`2f1e516e6780b93d7bfc86dcec0208c4fb87624d` of PR #212,
`JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean`.

Its `RetainedMovingCoefficientPacket` has exactly these fields:

```lean
{ reference := C
  principal := G
  zeroth := F
  principal_smooth := hG
  zeroth_smooth := hF
  principal_native := hGn
  zeroth_native := hFn }
```

All seven witnesses occur together in our explicit `C/G/F` constructed packet. The peer
`RetainedMovingCoefficientPacket.sectionMap` is the same literal
`C.tube.spatialRelativeSection C.background C.backgroundDomain
C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)`.
The selected original member, both Hilbert coordinates, complete chords,
moving tracks, radius, state completion, and weight `δ` are unchanged.

Consequently our state-plus-neck Fredholm conclusion has the exact type
required by that packet's `section_onto_of_geometricFredholm hT`, after
constructing the displayed record. This uses the already supplied positive
neck hypothesis `hT : 0 < p₀.1`; it does not change the homotopy parameter.

The displayed coefficient record is the explicit existential packet above;
it is not an assertion that hidden coefficient presentations of the active
factory are definitionally identical. The active factory now has its own
literal geometric-Fredholm theorem, so a downstream consumer for that
factory can retain its `P` or use the displayed same-reference derivative
identities. No onto conclusion for positive neck is claimed here.

The #209 eight-module closure has not been imported into this PR. This note
records the exact downstream construction and definitional compatibility;
the combined onto application should be compiled after that peer source
is integrated. This source review is not presented as a completed build or
as closure of the separately owned onto action.
