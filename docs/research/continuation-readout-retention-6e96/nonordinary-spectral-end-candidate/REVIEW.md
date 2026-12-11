# Original cylindrical spectral end: source checkpoint

Status: **UNCOMPILED; independent source review pending.** This is one new
research owner for action `continuation-maps--breaking-sliced-inverse`
(issue #213), not a production contribution or an accepted action closure.

Prepared at 2026-12-11 00:00:09 UTC against immutable main
`916e927b6bdb9dde0f3dc155eb1594edf171711c`. The workspace was offline;
the draft was assembled from exact public GitHub source in memory and
published directly as readable research source. No compiler was run.

## Exact result

The public theorem
`exists_cobordismFixedBoundary_originalSpectralDirectionalEnd`
accepts the supplied native spatial section C, its literal tube T and
ambient frame F, one actual constant chord face, the actual two brane
embeddings and their endpoint lifts, and the original identity-flow
`EndSpectralRealization` for the full chord g at a gap strictly above
the already supplied weight δ.

It constructs **one** L∞ raw-jet symbol B before the directional slope a.
The same B has both of these almost-everywhere descriptions:

- ds + the literal `cobordismFixedBoundary_timeEndComplex A F positive`
  acting on dt;
- ds + the limiting principal of this same C, evaluated at the original
  `cobordismFixedBoundary_limitBackground i u F positive`.

For every |a| ≤ δ, the actual completed weight-zero directional operator
`stripJetOperator 0 Q 4 (stripDirectionalSymbol B a)` is invertible.
Q is exactly `cobordismFixedBoundary_framedEndpointPlanes` for that
same F and the supplied original endpoint lifts. No numerical inverse
bound uniform over a or over component strips is claimed.

The source is 9536 UTF-8 bytes / 197 LF lines.
SHA-256: `f0b19b300eed90a4614078cb8f23814bbef0408c8936a861acc3bb2a2b04f99b`.
Git blob: `91ff2b45144bd84b147d46710c6fef4ad963ea17`.

## Why this follows from the original data

1. The constant end coordinate is the original F.frame at the specified
   compactified face and midpoint. The physical point equality is
   explicit. It does not identify arbitrary frames or merely equal
   supports.
2. The actual fixed frame reads the two original embedded tangent ranges.
   Their Lagrangian property follows from the original Lagrangian
   embeddings and symplectic transport.
3. The `BraneData.TangentAt` inclusions are constructed using the actual
   endpoint lifts and literal tangent-space cast. The embedding-brane
   definition is pinned to `CobordismFixedBoundaryOriginalSideTangents`;
   it preserves the original model, carrier and embedding.
4. Production `zeroHEndNormalizedACS_shiftTransverse` compares this
   physical frame with the original spectral witness at the full chord.
   The gap is evaluated in the original spectral norm. Only
   |a| ≤ δ < gap is used. No equivalent-norm gap transfer is inferred.
5. Production `signedEnd_isInvertible_of_shiftTransverse_on_closedWidth`
   supplies the actual completed inverse at that exact slope.
6. The L∞ symbol is constructed from the bounded continuous time path on
   the whole closed width using `exists_stripCRJetCoefficient_lp`.
   The actual native smoothness and frozen-principal readback come from
   `contDiffOn_cobordismFixedBoundary_timeEndComplex` and
   `cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal` for C.

The sole new public declaration is a theorem. There are no new public
definitions or private helpers; the source contains one anonymous local
`Fact ((1 : ℝ≥0∞) ≤ 4)` instance. No axiom, placeholder proof or assumed
invertibility appears in the new source.

## How the actual selected moving endpoint supplies its inputs

The production `JointWindowWeight` gives a
`MixedStageCobordismRelativeUniformStripFamily` at the original
family member. That family retains its frame, round profile, tube,
reference section and weighted section certificates. Its round profile
supplies the actual end-frame constancy needed by the lemma.

For an actual strip, the endpoint chord is input on the positive face
and output on the negative face. The production identities `u.atInput`
and `u.atOutput`, together with
`Native.Gluing.chord_constant_of_zeroHamiltonian`, give both the
constant-face equation and the explicit physical point match.
The endpoint lifts come from the actual brane memberships.

The original `OriginalPacketCylindricalWeight` supplies
`EdgeMemberSpectralRateWeight` for the selected outgoing and incoming
members. Its original identity-flow `EndSpectralRealization` can be
used here only after preserving or proving the **entire BraneData**
identifications with `cobordismFixedBoundary_embeddingBrane`, and the
same full chord. Equal support sets alone are insufficient. This
checkpoint does not implement that final selected-family caller.

The theorem is also applicable to any zero-H physical endpoint with this
literal native section presentation. It does not by itself attach the
compact nonzero-Hamiltonian endpoints: those require the existing
Hamiltonian-flow normalized-end route and their actual coefficient
readback.

## Remaining whole-operator work

This result removes the need to choose a new small signed interval for
the **timed end model**. It does not invoke the older cylindrical
whole-strip theorem, which additionally asks for signed constant-core
inverses. Those extra core inverses are not consequences of this result.

There is a faithful prospective route using the newer production
`continuation_isFredholm_of_exactSignedFrames`: that theorem treats
the compact middle at weight zero with its actual compact potential,
rather than demanding a signed constant-core inverse. Constant scalar
shifts cancel through the actual variable frame corrections by
`commutator_subtractScalar`. To complete the endpoint application one
must construct the corresponding actual shifted tail frames and derive
their covariant defects from the retained profile and coefficient
limits, then apply the compact-core theorem on the same original
section. This assembly has not been implemented in this checkpoint.

After such Fredholmness is established, the existing
`exists_stripDirectional_rightInverse` can use the original component
surjectivity. The original index-one/kernel/physical phase and the actual
preglue comparison remain distinct same-data attachments. This theorem
neither assumes nor proves those later conclusions.

## Source-level verification and limits

All direct mathematical APIs used above were read from the pinned
production sources. The exact definitions of the original brane
presentation, `TangentAt`, the timed principal and the normalized
spectral comparison were inspected. Domain annotations use
`Floer.openStrip` explicitly, and the physical C is a declaration-local
argument. The original closed-width and ambient-parameter inference
pitfalls were avoided by typed intermediate facts.

This is a source-level mathematical construction only. Module
elaboration, imports, generated declarations, full theorem telescopes
and kernel axioms still require the ordinary independent review and
fresh hosted gate. No main source, manifest, workflow, controller,
blueprint, paper or existing selector was changed.
