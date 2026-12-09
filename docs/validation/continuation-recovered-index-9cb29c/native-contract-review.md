# Continuation recovered index: mathematical contract review

## Decision and scope

The new code proves a substantial fixed-datum realization: the derivative of
the original restored continuation section at the retained correction is
literally the spatial linearization of a canonical completed native section
centred at the same recovered map. With the original phase-slice inverse and
smallness inputs, that actual native linearization is Fredholm of full index
one. This is stronger than transferring surjectivity or placing an arbitrary
operator next to a map.

It does **not** yet prove the complete original action
`continuation-maps--breaking-recovered-index-one`. The action's evidence and
assumptions explicitly require identification with
`RetainedNativeChart.stateLinearization` in the retained original continuation
atlas. The new `RecenteredFixedCoefficients` record has the actual fixed-datum
coefficient section, but it does not contain the original full Hilbert
parameter family or the native zero-neighbourhood homeomorphism required by
`RetainedNativeChart`. The blueprint action must remain Open.

This document reviews mathematical content and the original contract. Fresh
compiler receipts, exhaustive axiom audits, and the independent review of those
receipts are separate evidence. It does not declare acceptance of the full
action or assert a new unconditional proof of the paper's gluing theorem.

## Exact source snapshot

All paths in this table are under
`JainFirst/Unconditional/ContinuationBreakingIndex/`. The review is bound to
these SHA-256 content hashes, rather than to a later branch name.

| Source | SHA-256 |
| --- | --- |
| `NativeTube.lean` | `b910e0c24e53ecceea08ec58e5246a749b983f627d13a4150b435f172ffbc416` |
| `NativeCoefficients.lean` | `40e356dd5299979b0f41d704e543bbc462e9b12af7d0ccfb56a047c0b7abc7cf` |
| `NativeRadius.lean` | `e21837100ca09d6ec12cc140e0082840487295f832823c8f618667bda6e267a1` |
| `CoordinateJetsBound.lean` | `26a45f04388c93675a426fe8b47d2901c1e7a31df4d9ee2477c8ea2f6c1ad1bf` |
| `CoordinateJets.lean` | `998c45a06cdb92d193bd22ee8fc70ed9d75564299e2be692c101f1723de86862` |
| `NativeCoefficientBackground.lean` | `18c058bdfabc2c3883cdc86681906d8d808e7773e0ea4a576456a20cc773e275` |
| `NativeSection.lean` | `c9431e952b1652f8bc6f9ce2de1af0e78d3ae21988514b0db93a575e36d99fa8` |
| `NativeIndex.lean` | `701ba7244e4d9bd15c45a27bcd6176f58796708900fbc9d4b599653baeba3c90` |
| `RightInverse.lean` | `22b63df29698858d3a7b19548f4ab4cfbe80b914a99ba76906c71df348c3f478` |
| `OriginalInverse.lean` | `6b0dc8f80059f1efc80cb39debc05162a8ff186f7082e090134615cd78dfb7ed` |

The original action was read in `blueprint/milestones.json` and
`blueprint/math-references.json`, with the baseline source at
`9dbd80da03fdfceed5a59da7c11d044bd89a5fa7`. Its scope includes the same selected
problem, ends, tracks, original weight, preglue, frames, phase and coherent
correction family. Only neck thresholds may be increased.

## What the actual geometric construction establishes

Let `S` be the supplied original `FramedSectionAt`, `b` its retained correction
in the original smooth core, and write `ξ` for `S.tube.fullBoundedValue b`.
`recenteredTube` in `NativeTube.lean` is the actual translated physical chart

\[
T_b(z,x)=T(z,\xi(z)+x).
\]

Its source is the identical `StripW1p δ S.planes 4`: neither the growing weight
nor the moving boundary-plane family is changed. Its initial radius is the
remaining original value margin. The code proves that its compactified map is
`T.map (b+x)` on the entire new region, including both ends and both sides of
the compactified square. It proves smooth-core membership under translation
in both directions on that region, and equality of the actual tangent frames.
The frame equality is derived from the fibre derivative of the translated
tube. No frame conjugacy is supplied as a hypothesis.

The smaller chart subsequently used for coefficient construction has radius
half this remaining margin. This is a local chart around the recovered map;
the original pregluing region and correction are unchanged. `NativeRadius`
proves that this restriction preserves the actual maps and frames on the
smaller region. The extra margin is necessary to put the bounded background
inside an **open** coefficient domain uniformly over the entire new fibre
ball.

Smooth membership in a weighted Sobolev core alone does not provide a global
bound for `Dξ`. The code therefore derives that bound. `CoordinateJetsBound`
uses compact coercivity of the injective vertical derivative of the original
readout. `CoordinateJets` combines it with the original feature-jet bound and
the native strip's existing full end-jet theorem. It bounds the derivative of
the same original coordinate function. `exists_actualCorrectionJetBackground`
then constructs a compact bounded background of `(ξ,Dξ)` from this result.
There is no additional bounded-correction-jet premise in
`exists_recenteredFixedCoefficients`.

The new principal and zeroth coefficient functions are explicitly

\[
G_b(z,x)=G(z,\xi(z)+x),
\qquad
H_b(z,x)=\partial_s\xi(z)
 +G(z,\xi(z)+x)\,\partial_t\xi(z)
 +H(z,\xi(z)+x).
\]

Both derivative terms in the zeroth coefficient are retained. The
`NativeCoefficients` proofs identify these expressions with the actual
principal and zeroth residual of the recentered physical tube at the actual
source pair `(s,t)`. In particular they use the original continuation datum,
including its source dependence, rather than an autonomous replacement.

`NativeSection` defines the new completed section by the existing
`spatialSection` construction with those actual coefficients. Its centre
coefficient vanishes because the supplied native recovery solves the original
continuation equation. On the smooth core both the new section and the
translated original restored section equal the same weighted physical
residual in the same frame. Continuity and density of the smooth core extend
this equality to every completed state in the new open region. The resulting
theorem is the exact identity

\[
L_{\mathrm{native}}=D F_{\mathrm{original}}(b).
\]

The proof uses equality near zero to transfer derivatives. It does not assert
global equality of the two sections outside their coordinate region, where
the completed constructions can have different default extensions.

`exists_actual_nativeLinearization_index_one` in `NativeIndex.lean` applies
the actual small-state index theorem to this identity.
`exists_actual_native_family_index_one_neck` supplies a common later neck
for a supplied `BreakingFrameFamily` with the original phase inverses and an
exponential correction bound. These results consume the preceding gluing and
native-recovery data; they do not construct the phase inverse, coherent
correction, smooth recovery, finite energy or end jets. The existing finite
aggregation lemma in `Family.lean` can combine supplied family tails without
changing any family. The final original paper-carrier and retained-atlas
statement is not claimed here.

`RightInverse.lean` makes preservation of the supplied inverse explicit. For
the literal full-source right inverse `Q`, with `D.comp Q = id` and
`Q.range = phase.ker`, `sliceEquivOfRightInverse` uses exactly `D` restricted
to that kernel as its forward map and `Q.codRestrict` as its inverse. Its
reinclusion is exactly `Q`, and the inherited kernel norm preserves its
operator norm without changing the constant. The exact-range hypothesis is
consistent with the predecessor `continuation-maps--breaking-sliced-inverse`,
whose stated conclusion is an isomorphism of the entire phase kernel onto the
original target. It is not inferred merely from surjectivity of `D`.

The two consumers in `OriginalInverse.lean` take that original `Q` and its
original full-source bound directly. `NativeIndex.lean` likewise measures a
slice inverse after inclusion into the original completed source. The code
does not select a replacement inverse or alter its norm. Both the individual
and family consumers preserve the original phases, inverse values, corrected
states and literal maps; only the family neck threshold is increased.

These final inverse consumers have been reviewed here at source level. The
frozen `NativeIndex` and `OriginalInverse` diagnostic receipts
`1796826699599562774` and `1796826729419625404` respectively have exit code zero,
stable input hashes, and source hashes matching the table above. This review
does not replace the expanded origin/type/axiom audit or the separate complete
executable-evidence review.

## The remaining original atlas attachment

Two genuine routes remain. One is to extend the newly realized section to
the original full Hilbert parameter family and prove the local homeomorphism
between its full zero set and the native continuation carrier, producing an
actual `RetainedNativeChart`. Another is to construct a bounded geometric
coordinate transition to an actual retained atlas chart and identify their
full derivatives. Neither route is replaced by the fact that their centre
maps agree.

For the second route, the intended field is the actual composition of the
two tangent frames, with its pointwise inverse. Its completed source map must
include the product-rule derivative slots and carry the original moving
trace planes in both directions. The maintained theorem
`fredholm_index_stripJetOperator_of_fibreGauge` in
`JainFirst/Native/StripAnalysis/FibreGaugeIndex.lean` is an appropriate final
consumer. At the same solution the full CR correction is expected to vanish
exactly; that vanishing must be derived from the geometric first-jet identity,
not assumed in place of it.

The `RetainedNativeChart` interface does not itself retain the compact
physical readout and bounded frame-jet certificates emitted by its
constructors. A practical route is an additive wrapper around the original
compact and moving continuation chart constructors which retains their
actual tube/readout/frame certificates. Combine those native certificates
with the original framed readout and the bounded correction jets proved here.
Compact smooth-left-inverse composition can then prove the two actual
`StripFibreMap` bounds. The autonomous strip results
`RoundGraphRelativeFrameMaps` and `TrineSpatialOffCenterFrameMaps` provide
templates, but they are not already a theorem for the full continuation
datum and every required moving track. The continuation first-jet and exact
trace identifications still need proofs.

An alternate argument through local dimensions would need full native zero
neighbourhoods for both sections and a proved dimension-invariance theorem.
Continuity or injectivity of only the recovered gluing curve would not suffice.

No additional premise asserting any of these missing gauges, their bounds,
or the desired index equality should be counted as completion of the original
action. The current result records the fixed-datum construction and the exact
remaining atlas obligation without changing the manuscript.

## Separate disc norm review

The accompanying `disc-norm-review.md` was checked against the exact theorem
statement and the original disc inverse action. Its obstruction concerns
uniform inverse bounds in the stated measured norms on an existing ordinary
face; it does not assert nonsurjectivity. A bounded inverse on a closed
normalization kernel with the inherited norm would give a full right inverse
by composing with the inclusion, so changing only the normalization does not
remove that obstruction. The statement is conditional on the displayed
physical-domain, weight and face hypotheses.

The manuscript does not prescribe that particular unsubtracted conformal
Sobolev norm. Consequently this review supports a correction to the analytic
formalization setup, not a claim that the manuscript's geometric gluing or
Jain's conjecture has been refuted. No manuscript edit is justified by this
norm obstruction alone.
