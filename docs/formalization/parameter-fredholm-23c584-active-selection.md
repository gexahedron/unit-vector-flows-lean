# Active moving-section compatibility after the identity-face merge

This note records a source-level integration, not kernel acceptance.
The parameter-Fredholm action remains Open until the explicit fresh gate succeeds.

## The compatibility issue

Main commit `188fe6093c418124f56034e20da6e59f71b024e6` introduces the
concrete `retainedMovingSection_at_regularMember` factory through
`select_retainedStageSection`. At zero neck that factory uses the original
regular cylindrical certificate's reference. An independently chosen existential
Fredholm reference cannot be identified with this prescribed choice.

The earlier `RetainedMovingNativeSectionAt` predicate remains unchanged.
Our joint `C/G/F` construction still projects to that existential predicate, but
that fact alone does not attach Fredholmness to the new active factory.

The integration base is `337d92aa9457aa3a2ab0fe539ae61d8f39ecfc80`.
The first active-factory source checkpoint is
`5ee9970357dae202a2055357f017f1afa9d7859d`.

## One retained packet in both branches

The existing `NativeSectionChosen` structure now retains a
`stateFredholm : stateDerivative.IsFredholm` field. Its reference, section,
state and parameter derivatives, and complete native property block remain
the existing fields. The public selectors and old theorem names remain in place.

At zero neck, `zeroChosen` already extracts one original weighted cylindrical
certificate and proves `L = C.linearization` for the actual section it returns.
The new field is precisely the transport of
`MixedStageCobordismRelativeUniformWeightCertificate.fredholm` through that
same equality. The existing surjectivity conclusion uses the same certificate.
The original radius restriction, completion, weight, frame, full chords and
both Hilbert coordinates are unchanged.

In the generic branch, `genericChosen` obtains the actual reference from
`exists_retainedMovingRelativeSection_fredholm`. It supplies that exact
reference to `movingRelative_nativeContinuationSection_at_reference`.
Both producers display the same almost-everywhere physical state formula on
that one completed space. Extensionality of the continuous linear maps and
the `Lp` representatives therefore identifies the returned state operator
with the constructed Fredholm operator. The finite coefficient presentation
need not be identified across the two producers; the actual operator is
identified on the identical reference and completion.

This is an operator equality on one reference. It is not an equality between
separately chosen references, and it does not assert that every arbitrary
`MovingReferenceReadout` has the special asymptotic provenance used by the
generic Fredholm construction.

## Literal active-factory conclusions

`MovingRegularAttachment.lean` applies these retained proofs to the literal
`retainedMovingSection_at_regularMember` result. Its public conclusions are:

- the derivative of that section in the state variable is Fredholm;
- the derivative in state and real neck is Fredholm, with both original
  Hilbert coordinates fixed at `p₀.2`;
- the same selected function simultaneously has these Fredholm properties
  and the already established identity-face surjectivity at `p₀.1 = 0`.

The neck conclusion differentiates the affine inclusion
`(x,T) ↦ (x,(T,p₀.2))` in the retained joint derivative. Its new column is
the real-neck restriction of the existing parameter derivative. The existing
finite-dimensional Fredholm stabilization theorem then applies. No universal
Fredholm assertion is made for the infinite-dimensional Hilbert parameters.

The inputs are the existing active factory's original retained selection,
stage regularity, incoming-stage condition and spectral-rate certificates.
No additional target Fredholm, index, chart compatibility, or surjectivity
premise is added.

## Constructor and validation scope

The accompanying constructor inventory checks the complete sixteen changed
`JainFirst` source files from
`13c29c8c9b0a1e640124e35d07032774952cd8a3` to main188. The earlier complete
source tree has no `NativeSectionChosen` occurrence. All changed source
bodies were verified against their Git blob hashes. In live source the new
record is constructed only twice, both in `SelectedIdentityAdoption`;
both constructors now fill the additional field. The selected attachment
projects the packet and the original identity audit names its type and
constructor. Historical diagnostic source copies are preserved unchanged.

The contribution manifest contains 36 implementation roots and six audits.
It explicitly rebuilds the changed identity adoption module, the unchanged
active selected-attachment consumer, and the new Fredholm attachment.
The new audit inventories every actual-origin declaration in those three
modules, including private and generated declarations; checks required public
heads and their origins/kinds; prints complete types and required definition
bodies; and limits recursive axioms to `propext`, `Classical.choice`, and
`Quot.sound`.

The import-closure review and the new explicit fresh compilation are separate
gates. Neither source inspection nor a previous audit log counts as their
successful completion.
