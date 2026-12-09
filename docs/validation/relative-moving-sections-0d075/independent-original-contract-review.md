# Independent original-contract and source review

Action: `continuation-analysis--parameter-sections`; claim #170.
Reviewer role: independent contract reviewer `claims_scout`.
This review is mathematical source review. It does not assert compiler or artifact acceptance.

## Reviewed source snapshots

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionJointReadout.lean` | `fea772c033bbd5de1a23ee906142dfb1373627e586915b043c08b32a5b0e74e6` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceGeometry.lean` | `4562ca8ad364c3d4a120cb5019e93aceea2a5461fe6c97003dc57bd2a7195276` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReference.lean` | `58688a08059b0441fec500cc92c93d8ca577dfbae91b2aa490261cabc4735cc3` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingNormalize.lean` | `4abc01e587d76b369fdeb379c5a5491838bf44bffce92226e63fc1446c102603` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingCoefficients.lean` | `e4cc4140ebe1ce6c3d9774fe93880f66ede1d32c88030f4fe6af08f58c778f2d` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingZero.lean` | `be0b250975008313edac2d1ed08601555ebee38a67f9c6bb99a0a6df3e6aefae` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceTransport.lean` | `aa8a8ac8564ca103f8de6cd44e6a0945d565ae5119a4d73644b1ec80fcc04db6` |

## Original contract

The full native residual of the same original H_tau,c must be jointly smooth in the original state, geometric homotopy parameter and permitted relative perturbation parameter. The original catalogue also retains full chords, actual moving tracks, the parameter tangent in the same frame and completion, and local native zero correspondence including relative boundary charts. Its three original prerequisites remain unchanged. A narrower constructed implication cannot close the action.

The manuscript's current section 3.1 uses `translatedData`: two relative Hilbert directions, with the original selected bplus and bminus held fixed and shifted by the original relativeScale. The older `selectedData` uses one central perturbation and is a distinct family. The construction must not identify these families without an explicit mathematical bridge.

## JointReadout source finding: pass

`jointVertical` varies only the state displacement. `jointHorizontal` varies only the spatial feature while holding the homotopy parameter and displacement fixed. The resulting `jointPrincipal` and `jointZeroth` retain the derivative and value of the same parameter-dependent readout. Both horizontal source derivatives remain in the zeroth coefficient. The joint smoothness argument includes the parameter in the actual differential of the physical readout; it does not assume the desired coefficient smoothness.

The Hilbert parameter P is separate from the finite spatial feature X. No finite-dimensionality or properness of the Hilbert parameter is assumed. The finite-dimensional assumptions are on the physical fibre and ambient coordinate target, as needed for the smooth left inverse.

The native-matching theorem specializes the actual joint readout at the same parameter a, retains the whole radius of S(a), and derives both native coefficients from the exact tube readout and actual source saturation. The target coefficient equalities are conclusions, not premises. The generic readout, injective domain and saturation are explicit inputs at this layer and must be constructed in the original-family application.

## ReferenceGeometry and Reference source finding: pass

The actual original solution u at finite neck T0 is pulled back by the exact relative gauge T0 to 0. This is only a spatial coordinate change: no claim is made that the pulled-back map solves the identity-neck equation. The inverse gauge returns the original map. Both complete chord paths remain fixed and every sphere factor is unchanged.

The planar frame is the constant complex frame. Sphere frames and the original ambient-position first jet receive boundedness from the supplied original full end jets. The compact clock has genuine zero tails, yielding a bounded first derivative. The construction never assumes the requested reference finite readout or completed nonlinear coefficient realization.

A compact tube and coefficient radius are selected once. The retained finite readout, background, open domain and final weighted tube all use that same radius. Pushing Raw by the actual gauge 0 to T0 produces the physical reference S. The readout is exact for every displacement in S's ball, its source clock agrees after the fixed bounded-length saturation, and the sphere-nonzero ambient domain is invariant under the planar shear. The state completion retains the original weight. The boundary planes are checked against the actual gauge-image branes, and full input/output paths and both supports are retained.

The initial fixed lower embedding condition is explicit: its range equals the zero-neck profile support for every compactified source point. The paper-specific attachment must instantiate that condition with the actual retained geometric embeddings. The upper gauge is the identity on the upper side; the gauge-image formulation in the tangent fields does not permit a different upper brane.

## MovingNormalize, MovingCoefficients and MovingZero source finding: pass

`fullAmbientNormalize` keeps the complex planar coordinate and all sphere positions. Its smoothness is asserted only on the exact open nonzero-sphere domain; its arbitrary total extension at zero is not used for native matching. Inclusion is a genuine left inverse.

`moving_coefficients_of_retained_readout` constructs G and F using the same actual parameter-dependent readout, full ambient normalization and literal translatedData. It derives all four coefficient obligations. The original, possibly nonsplit complex structure of A is retained; no central product splitting is assumed. The actual translated Hamiltonian is jointly smooth in both original Hilbert directions. The original coefficient domain is preserved for every parameter, while native physical matching is correctly confined to the fixed finite-neck neighborhood. The source clock cutoff, readout radius and background jet are retained.

`MovingZero` holds S's completed coordinate source, value reader, weak derivatives, radius and core fixed. Only physical maps, inverse frames and native G/F coefficients are postcomposed by the parameter gauge. This is the correct moving-tube chain rule; the coordinate weak derivative must not itself be replaced by a physical-gauge derivative. Smooth-core zero equivalence follows from the actual residual readback, continuity and the open-strip measure; arbitrary completed zero recognition gives the original coordinate weak equation. The module explicitly leaves completed-zero smooth recovery and native-chart coverage open.

`MovingReferenceTransport` retains the full original chord paths and both physical boundary carriers at every later neck. Its tangent formulas use the actual composition of the two gauge motions, identified by the exact clock cocycle, so no additional boundary embedding is chosen. The upper side remains the original fixed support. These are geometric readbacks, not new equation assumptions.

## Full-action gaps that must remain visible

`ContinuationStripFullEndJets u delta` is supplied in both the existing compact attachment and the new reference construction. This is a genuine analytic premise about the original relative-family solution at the original retained weight. It is not the final joint-smoothness conclusion in disguise, but it is not discharged merely by constructing a reference chart. Full action acceptance needs a theorem supplying these end jets for every required relative H member, or an exact invocation of an accepted prerequisite already furnishing that same witness. No smaller weight or independently selected continuation datum may replace it.

Native smooth-core zero equivalence and a regional completed weak equation are useful intermediate conclusions. Full local native zero correspondence also needs the actual relative boundary chart, completed-zero regularity and the appropriate converse/readback on the same family. Existing selected-K native chart coverage cannot be silently applied to relative-H members.

The remaining coefficient/section attachment must derive joint G/F smoothness, full native coefficient readback, actual local freezing and the parameter tangent. In the tangent, both the varying physical map and varying inverse frame must remain inside the derivative. The existing `moving_section_realizes` theorem already proves the abstract assembly from G/F inputs, so merely rewrapping those inputs would not discharge new mathematics.

## Scope and manuscript

No manuscript mathematical error is established by these sources. The current translatedData formula agrees with the manuscript. Local finite-neck source cutoffs are appropriate: one cutoff need not serve all arbitrarily large necks. A cutoff-defined extension may be smooth on a larger parameter set, but the original physical residual is asserted only on the proved parameter neighborhood. The original action remains Open while any full-action obligation above or executable acceptance remains unresolved.

## Executable evidence requirements

Every owned implementation root and the dedicated audit must pass fresh strict compilation. Reused inputs require the common exact source/configuration/import/output qualification. The audit must inspect every actual-origin declaration, including private and generated declarations, permit only propext, Classical.choice and Quot.sound recursively, verify every required public head's visibility/origin/kind, print full public types and relevant definition bodies, and include each new record's constructor type. Exact source, command, receipt and output bytes must be preserved. Cache hits or this source review alone are not mathematical publication acceptance.
