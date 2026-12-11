# Retained coefficient consumer: research contract

Status: **inactive, uncompiled research**. The companion [Lean source](RetainedCoefficientConsumer.lean) is outside the six implementation roots, the contribution manifest and the twenty-head Audit. It makes no compiler, axiom-audit or blueprint-acceptance claim.

## One construction, one section

`RetainedMovingCoefficientPacket` retains one selected `RetainedMovingReferenceReadout` and its principal/zeroth coefficients, smoothness proofs and physical native readbacks. `sectionMap` is defined literally from these fields by `SpatialStripTube.spatialRelativeSection`, with the original background, domain, radius, parameter and cutoff `|p₀.1| + 3`. It is not an independently chosen section with an unproved identification.

The constructor `exists_retained_coefficientPacket_native_and_conditionalOnto` invokes `exists_retainedMovingReferenceReadout` once, then `moving_coefficients_of_retained_readout` once. It reuses `moving_section_realizes` and `moving_section_jointAtCenter` for joint smoothness, the central zero and the exact smooth-core physical residual. It returns this packet together with the implication from geometric Fredholmness of **its own** section to surjectivity of its full derivative. The Fredholm implication is inside the existential scope.

`section_onto_of_geometricFredholm` is a direct application of the existing `retained_moving_section_surjective_of_geometricFredholm`. Its premise differentiates the same section in state and real neck with both relative Hilbert coordinates held fixed. Its conclusion differentiates the same section in state, neck and both relative coordinates. There is no additional state-Fredholm premise and no finite-dimensionality assumption on the Hilbert parameters.

This is the manuscript specialization of the merged selected-reference producer. The original nonnegative weight and outgoing/incoming endpoint spectral-rate certificates stay explicit. The selected member, opposite comparison families, fixed members, full input/output chords, native solution and positive finite neck are retained. The consumer does not claim that an independently extracted witness of `RetainedMovingNativeSectionAt` equals this packet's section. Further native-zero and weak-zero properties may be obtained from the same lower-level suppliers using these retained fields; no chart geometry or native atlas is reconstructed here.

## Exact source boundary

The supplier APIs were read at PR #173's final source `b9cd2770ab2b6aaa0ac107a113eb9b21ccc2a14c`, merged as `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`:

| Supplier | Git blob |
| --- | --- |
| `NativeRelativeContinuationSectionMovingReferenceSelected.lean` | `6f31073c71154ae43548fc1d2131dcb71d443e7a` |
| `NativeRelativeContinuationSectionMovingReference.lean` | `7d0c34c4d37c88e4560ad8f96c42da9d87fead75` |
| `NativeRelativeContinuationSectionMovingCoefficients.lean` | `27a3237a94eff112cc7f6dd435a471aa44084e8e` |
| `NativeRelativeContinuationSectionMovingAttachment.lean` | `ef80048bcd57012e9fc7eff55fb47b3eced98017` |

The selected capstone is `RetainedMovingNativeSectionAt` in `NativeRelativeContinuationSectionMovingSelectedAttachment.lean`, blob `8cd59791d9e0cbe9bf058570efe23cba828a235b`. Its existential interface forgets the coefficient tuple; the new packet retains it instead. This source inspection does not independently accept that contribution's compiler evidence.

## No Fredholm fact is hidden in the retained reference

Inspection of `MovingReferenceReadout`, its constructor and its concrete suppliers found no normalized analytic packet or Fredholm field to project:

- `referenceFrame` is a `CobordismFixedBoundaryAmbientFrame`, containing the frame, ambient matrix, matrix readout and smoothness.
- `referenceCompactTube` contains the radius, finite readout, injective vertical derivative and boundary-preserving geometry.
- `rawTube` is a `SpatialStripTube`, containing its completed value reader and geometric tube/frame data. The equalities `raw_compactTube`, `raw_frame_zero` and `tube_eq_relative_raw` retain the geometry; they do not assert an operator theorem.
- `exists_nativeContinuationWeightedTube_retainingCompact` constructs that raw tube from `exists_growingStrip_vanishingRepresentative` and the compact tube. Its output gives map/frame/full-end/boundary facts, with no Fredholm conclusion.

The precise remaining attachment is Fredholmness of the literal frozen operator

```lean
P.reference.tube.spatialLinearization
  P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
  (fun x ↦ P.principal (p₀, x)) (fun x ↦ P.zeroth (p₀, x))
  (contDiffOn_coeff_freeze p₀ P.principal_smooth)
  (contDiffOn_coeff_freeze p₀ P.zeroth_smooth)
```

or, directly, the exact geometric derivative used by the consumer. The existing `moving_geometricDerivative_isFredholm` converts Fredholmness of this same frozen operator into the required state-plus-neck Fredholmness; it does not produce the frozen-operator hypothesis. An analytic-packet route must establish the exact operator equality or source/target equivalences for this retained tuple. A packet for a newly selected chart, or equality only of centre maps, does not supply that attachment.

No PR #168 source is imported or duplicated. Geometric Fredholmness, completed-zero smooth recovery, native coverage and relative boundary charts remain separate obligations. Activating this draft would require fresh checking and an expanded owned declaration/type/axiom inventory.
