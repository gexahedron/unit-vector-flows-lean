# Original physical phase: independent interface review

Reviewer: `claims_audit`, 10 December 2026. This is a source-contract review,
not a compiler or artifact-acceptance certificate.

## Immutable upstream source

The reviewed primary phase implementation is commit
`22ae26adfe77c13985f3ca9af270aec517201d19` from PR #143. Its separately
validated selected-equation integration is `e781f88e356706c1aa09a6e30b2601e0ef811de2`.
The PR's branch head `25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae` is an earlier
checkpoint, so it must not be used to identify the later candidate.

Relevant immutable source paths under
`JainFirst/Unconditional/ContinuationPhysicalPhase/`:

- `ReferencePhase.lean`: `OriginalReferencePhase`, its exact domain and phase,
  and open-domain, continuity, centre-membership and centre-zero proofs.
- `ReferenceComponentTest.lean`: the compact interior window and normalized
  original physical covector.
- `PhysicalPullback.lean`: exact reference-chart readback and original
  whole-region phase pullback.
- `PaperPhaseContract.lean`: `OriginalPhysicalPhaseSlice`, both sign contracts,
  and the nine-case `PaperPhaseContract`.
- `PaperReferences.lean`: references selected inside the supplied retained
  frame family, with no replacement frame selection.

During final validation, PR #219 merged the physical phase-slice construction
into main `66fd24c6e772ed443a11acc99ccca074eee4425a`. The reviewer independently
re-read `ReferencePhase.lean` and `PaperPhaseContract.lean` at that immutable
merged commit. The original reference fields, `centre_tube`, domain and
identity-aligned phase are unchanged; the nine-case paper contract retains
the same compact and moving reference outputs. The exact-field comparison
below therefore also applies to the merged original record. The optional
direct-record convenience draft under `docs/research/` remains inactive and
uncompiled; it does not change the active nine-root inventory.

## Exact original reference fields

For `D : OriginalReferencePhase u S a0`, the original fields give:

1. `D.test : InteriorPhaseTest E`, including a smooth compact cutoff supported
   inside the open physical strip.
2. `D.test_support`: that same support lies in the fixed bounded
   `componentPhaseWindow D.width`.
3. `D.chart`, an augmented partial diffeomorphism with exact source
   `openStrip × ball 0 S.radius` and graph equal to `augmentedTube S`.
4. `D.centre`: the same tube's zero map, at `z - (a0,0)`, is the original
   autonomous map `u` on that window.
5. `D.normalized`: the integral of the same cutoff/covector applied to
   `S.frame 0 (z - (a0,0)) (mfderiv (stripMap u.map) z (1,0))` is one.

The exact scalar is
`physicalPhase D.test D.chart a0 (ContinuousLinearEquiv.refl R E)`;
its domain is `physicalPhaseDomain D.test D.chart a0`. The existing source
proves that this domain is open, contains `shiftedPhysicalMap 0 u.map`,
that this scalar is continuous there and that its value at that map is zero.
It does not yet prove the directional slope or small roots along a convergent
sequence. Its existing `centre_tube` theorem already proves the raw centre
equality required by the new derivative theorem; its support version is
exactly `fun z hz => D.centre_tube (D.test_support hz)`.

The original `SpatialStripTube` already provides its positive full radius,
smooth tube, injectivity, and actual inverse-frame derivative law. Therefore a
raw-field theorem deriving phase returns from the above data needs no new
inverse, weighted-norm, compactness-extraction, or representative assumption.
Its derivative under the negative-coordinate physical shift is minus one;
under `u(z + (t,0))` it is plus one. The chart's first coordinate remains fixed
during this derivative. Only the map value is shifted, and inverse vertical
differentiation reads the actual `S.frame` in `D.normalized`.

## Both signs and all original families

`OriginalPhysicalPhaseSlice.reference` is exactly the retained
`OriginalReferencePhase`. Its negative cases use shift `id`; its positive
cases use shift `fun R => -R`. The compact and moving outputs use the same
generic reference type. The nine `PaperContinuation` branches are:

- `ordinary`
- `compactPhysical`
- `compactFinal`
- `ordinaryToIncoming`
- `incomingToOrdinary`
- `selectedCompact`
- `ordinaryToSelectedIncoming`
- `selectedIncomingToOrdinary`
- `selectedMoving`, with its original direction Boolean

A theorem universal in the original target manifold and supplied reference
fields applies to every branch, both signs and every member. An adapter must
use those literal fields; choosing another phase or another reference would
not establish the original action. The centre hypothesis is already a
theorem of `OriginalReferencePhase`, not a strengthened premise.

## Original convergence input

On the inspected main source,
`JainFirst/Unconditional/ContinuationLimitUniqueness/Native.lean` defines
`NegativeConverges` and `PositiveConverges` by a supplied nonstationary
autonomous representative `u` and centres `a`, together with the original
central component at centre zero, full smooth strip readings and the exact
energy sum. `Convergence.lean` supplies `CompactReading` and `SmoothReading`.

The centre reading is `v_n(z + (a_n,0))`, hence it equals the physical readback
`shiftedPhysicalMap (-a_n) v_n`. It is only the autonomous readback that is
renormalized. The central continuation strip and the sequence `v_n` remain
unchanged.

For a small phase-return shift `q_n -> 0`, the correct necks are

- negative breaking: `R_n = q_n - a_n`, with eventual error
  `R_n - |a_n| = q_n`;
- positive breaking: `R_n = a_n - q_n`, with eventual error
  `R_n - |a_n| = -q_n`.

These are the signs used in the reviewed `Core.lean` source.
The compact-reading-to-compact-open reduction is mathematically valid:
arbitrary compact subsets of the plane are projected by
`(s,t) -> (s,chordParameter t)` to compact subsets of the closed strip,
and `stripMap` is constant in the clipped transverse direction.

## Review of the completed mathematical design

The route used by `Native.lean` does not assume a continuous return function.
`Core.lean` also retains optional wrappers with that explicit hypothesis;
those wrappers are not used by the final native consumers.
`SequenceRoots.lean` proves the needed sequence result from joint continuity
on the original open domain and derivative one at the limiting map alone.
The derivative supplies opposite signs at arbitrarily small symmetric radii;
continuity and the intermediate value theorem give a zero at each sufficiently
late sequence index. Choosing a zero minimizing absolute value on one fixed
compact interval proves that these chosen zeros converge to zero. This uses
the entire supplied sequence and does not require differentiability at the
nearby continuous maps.

`PhaseReturn.lean` applies that theorem to
`F(r,m) = phase(physicalTranslate(-r,m))` and changes the root sign to obtain
the physical shift `q`. `Core.lean` then supplies the two neck formulas above.
The signs are consistent throughout these three files.

Independently reviewed `Domain.lean`, `ReferenceIntegral.lean` and `Native.lean`
retain the same cutoff, covector, chart, original offset, tube and autonomous
strip. `referencePhase` has the same two measure restrictions as the original
phase. Its integral derivative temporarily uses volume on the cutoff support;
the equality back to the original restricted measure follows from that
support's inclusion in the open strip. The derivative normalization is the
original `D.normalized` integral, without an extra inverse or extraction
hypothesis.

The native conclusions keep the original sequence and limiting autonomous
representative, prove eventual positive necks, divergence, the exact `o(1)`
centre error, and vanishing of the same phase. They also retain the original
central `SmoothReading` literally. The proof uses only the value component of
the original end reading, so the stronger smooth convergence prerequisite is
sufficient. No paper correction was found necessary in this review.

## Acceptance boundary

This document records an independent source-contract review of the sequence,
domain, integral and native consumer design. The reviewer authored
`ReferenceDerivative.lean`; its independent proof review belongs to another
agent. Compiler acceptance, exhaustive axiom acceptance and source hashes are
recorded separately. This review alone does not certify fresh compilation or
closure of the blueprint action.
