# Same retained compact packet: index and translation route

This is a source/API checkpoint at the immutable production reference
`87902d293203e075fdf8d377aa7db3c0acc51da7`. It does not establish a new
compiled theorem or close the breaking-sliced-inverse action.

## What the ordinary proof actually uses

`NativeOrdinaryStagePhaseSliceInverseLocalModels.exists_actualOrdinaryLocalModels`
calls `exterior_directional_ker_finrank_le_one`. The proper-stage branch
passes through `NativeOrdinaryStagePhaseSliceInverseProperIndex` and
`selectedStage_index_one_of_isolated`. The latter uses the actual
`selectedOrbit`, its kernel equation, its normalized slice, and
`exists_selectedStage_nativeForwardSlice`, before applying
`stripIndex_eq_one_of_forward_slice`.

Consequently this is not a way to obtain the kernel upper bound before
constructing the physical translation. Its input chain proves index one
using translation and isolation, then transports that index and uses
surjectivity to compute the directional kernel dimension. The empty-stage
branch is separate and is not a source of a compact nonzero-H theorem.

## The generic isolation theorem

The production `Native/StripForwardPhaseSlice.lean` separates two steps.

1. `exists_stripPhase_forwardSlice` converts a continuous injective
   realization of all nearby zeros as actual nonstationary strips,
   an actual local translation phase, and its exact linear slice readback,
   into an injective continuous map of sliced zeros into the original
   translation quotient. It accepts general time-dependent Hamiltonians.
2. `stripIndex_eq_one_of_forward_slice` uses the actual derivative,
   Fredholmness, surjectivity, a nonzero normalized kernel orbit, and the
   preceding injective map into an isolated quotient point. It then proves
   index one by the normalized kernel slice and the isolated-level theorem.

Neither result constructs the weighted translation from topology. The
second explicitly requires the normalized kernel vector. An arbitrary
`StripSectionChart.SectionRealized` supplies only core-level physical
readback and does not itself include all-completed-zero recovery, a phase
chart, translation kernel membership, or an index value.

## Concrete weighted-translation attachment saved here

The new source uses the same `FixedSphereProductReadoutGeometry C`,
including `C = P.reference` for the actual retained packet. It makes no
new choice of C, P, frame, tube, weight, branes, or end chords.

| Input already retained | Actual use |
| --- | --- |
| Both full parametrized end chords and `ContinuationStripFullEndJets v δ` | Take the minimum of the two positive rates; it remains strictly greater than δ. |
| All-order ambient end jets | `exists_strip_longitudinal_bounds_of_chordJets` cancels the time-only chord after longitudinal differentiation and bounds the velocity and its derivative. |
| The same g's physical-feature first-jet certificate | `retainedPhysicalGeometry_matrix_firstJetBound` projects the matrix derivative bound. |
| Actual smooth injective ambient frame on the compactified square | The production frame product-rule theorem converts ambient velocity decay to the full native first jet. |
| `g.planes_eq_original` and the literal original side embeddings | The production boundary-trace theorem puts that field in C's actual trace planes. |
| The same physical nonstationary autonomous strip u and `v.map = u.map` | The production weighted-translation theorem gives the nonzero completed vector and an auxiliary normalized bounded functional. |

No decay hypothesis on a native representative, bound on a new frame, or
kernel condition is added. The map equality is used only to present the
same physical strip to the generic nonstationarity theorem. The constructed
strip has literal map v.map; it is not a new geometric solution.

The normalized functional is an auxiliary analytic slice for a possible
index argument. It is not asserted to be the original paper phase, and no
phase equality or replacement is claimed.

## The next kernel step is concrete but not proved by this checkpoint

The production
`Analysis/SpatialChartTranslationKernel.spatialChartPerturbedCR_translation_eq_zero`
already differentiates the true time-dependent Hamiltonian equation.
It retains the derivative of the ambient Hamiltonian vector field.

The existing
`CobordismFixedBoundaryTranslationLocalKernel` and
`CobordismFixedBoundaryWeightedKernel` wrappers specialize to zero H.
Their zero-H assumptions cannot be supplied from the current compact data.
The reusable generic primitive, however, allows a faithful direct
attachment to the original P's actual readout and coefficients, using
the same physical equation and g's actual zero-frame certificate.
This is the next construction; kernel membership is not concluded here.

## Completed-zero realization remains a separate attachment

The actual compact continuation homeomorphism in
`NativeSelectedContinuationZeroChartsCompactAttachment` is for the
one-parameter `ContinuationSectionCoefficients` constructor, with its
own exact feature/clock/readout equalities. Our retained relative P is
not that independently selected constructor, so equality by choice is
not valid.

There is useful general production machinery:
`NativePairedCompletedZeroRegularity.completedWeakZero_regular` handles
arbitrary Hamiltonians and derives smoothness, the exact original raw jet,
core membership and the classical equation for all completed weak zeros.
`NativeSelectedContinuationZeroChartsSelectedRecovery` then builds
finite-energy native strips from the actual selected weak equation,
actual readout, end jets and literal tracks. These interfaces make a
same-P forward realization plausible, but its actual coefficient,
physical-readout and zero-to-native hypotheses must be derived from P
before applying the generic isolation theorem.

No same-P index-one theorem, one-dimensional translation kernel, original
phase response, uniform inverse bound, or final sliced splice is claimed.
