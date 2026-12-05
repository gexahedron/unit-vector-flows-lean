# Final source review: native chain Maslov geometry

**Verdict: PASS.** Reviewed by `/root/base_gluing` on 2026-12-05.

The native specialization computes the existing closed determinant Maslov evaluation of the actual source-minus-chain class from the physical boundary readouts. It constructs the actual extending frames and their complete matched end-face equalities, rather than taking an index or energy identification as input.

## Review scope and authorship

The reviewer authored only routine elaboration/strict-linter fixes in the root-authored Boundary draft: removed unused FiniteDimensional helper instances, replaced a dependent rewrite by definitional change, and supplied the existing continuity proof explicitly. All four requested native interfaces and the nativeBoundary_plane proof were preserved. The mathematical constructions in all seven implementations were authored by root; the earlier four-root generic review was fully independent and involved no edits.

This supplements `chain-maslov-geometry-review.md/json`, which separately seals the generic construction. The final eight-root check revalidated 236 current source/config/direct-import/artifact/log fingerprints. All roots passed strict compilation with warnings as errors and all five output artifacts. The exhaustive audit covers seven implementation owners, 152 declarations including 90 private/generated declarations, and 35 public heads (24 theorems and 11 definitions), with only the three standard axioms. No fresh whole-project compilation is claimed.

## Mathematical review

### Genuine physical extending frame

nativeCoordinates reads the same physical fibre through the supplied complex coordinates and one fixed complex model change. nativeFrame is the actual mixedStageRelativeComplexFrame precomposed with the inverse measured axial gauge; its continuous total-space realization preserves the original u.map. nativeFrame_apply exposes the literal original centre-frame map and forward Hamiltonian differential.

### Whole matched end faces from full-chord normalization

nativeFrame_end_eq uses the exact equal full Hamiltonian chord and supplied certified tails. Straightened end maps are constant, and certified product transports agree along each complete end with their midpoint value. This converts the actual midpoint modelComparison readout identity into equality of the whole physical native frame at arbitrary end choices d,e, including true-to-false chain matching. No endpoint point alone is substituted for the full chord path.

### Original boundary tangent planes and unchanged angle

The boundary frame uses the forward measured axial gauge, cancelling precisely the inverse gauge in nativeFrame. A fixed conjugacy a and reference real-form change Q0 preserve the actual squared-determinant lower-minus-upper angle. nativeBoundary_plane maps the same native reference plane through the actual boundary frame and actual extending frame to the original mixed-stage brane tangent plane. The proof uses the exact existing spatial tangent-plane readout; it does not postulate a phase or Maslov equality.

### Literal native closed class

stageClosedDifference_eq_signedSquare proves equality in the existing labelled relative class group by the original strip polygonClass equality and naturality of signedSquareClass under the actual pair-class map. The native closed difference is not redefined. Its endpoint class cancellation is the existing full matched-chain construction.

### No hidden analytical identity in the geometric carrier

Independently inspected BoundaryReadout in NativeSelectedStageChainFredholmReadout: its fields are coordinates, complex and symplectic compatibility, continuous axial and boundary frames, and the actual boundary-plane equality. It has no index, energy, Maslov, compactness or provider field. angle is the actual existing squared-determinant boundary angle. The native theorem requires physical readout matching and certified tails explicitly, as geometric obligations to be discharged by the retained Fredholm construction.

### Exact common model and native specialization

nativeClosedMaslov_eq_readoutAngle chooses one complex isomorphism a from the full positive-dimensional Euclidean model to the original dart model and one reference change Q0 for the entire source and chain. It constructs source-output/first-output, source-input/last-input and every adjacent input/output squared-determinant frame equality, invokes the generic actual closed-class theorem at the dense finite strip parameters, and rewrites only the proved native boundary-angle identity. The result is the actual native closed determinant Maslov times 2*pi equal to source angle minus summed component angles.

### Orientation and scope

The output face is false/0 and input face true/1; adjacent chain faces are input-to-output. The source input equality is used with hIn.symm, consistent with the literal endpoint order. Source-minus-chain and lower-minus-upper signs agree throughout. The geometric result assumes round-Hamiltonian alignment and a nonempty dart type; the unchanged proper-stage consumer supplies these, while no empty-stage selected-index or uniform inverse conclusion follows here.

### Exhaustive kernel evidence

The strict audit imports all seven actual owners publicly and with import-all; it inventories every private/generated declaration by actual module origin, checks 35 exact exported heads and theorem/definition kinds, and recursively restricts axioms to propext, Classical.choice and Quot.sound. All eight current strict receipts, source/config/direct-import identities, five output artifacts and logs were independently rehashed.

## Exact sources

| Module | Source SHA256 | Strict seconds |
|---|---|---:|
| `NativeSelectedStageChainMaslovGeometrySections` | `0a41d4acb925487c5be50fbaf8ecfbf96a32bf99a0e8c4818dea17e457516b1d` | 3.42 |
| `NativeSelectedStageChainMaslovGeometryLifts` | `8e43fed3a32417e83272e082691f9586a492b816509a7350e6951b18fe01731e` | 2.94 |
| `NativeSelectedStageChainMaslovGeometryAngles` | `c5871798999aba7b073c421847425951bff1c61b1e7a6921c2f053027b821f72` | 4.19 |
| `NativeSelectedStageChainMaslovGeometry` | `ce416e93d8843d58c12001ff026f9e8e5a7242d81721afa300d3f6f7fc9c2483` | 11.31 |
| `NativeSelectedStageChainMaslovGeometryFrames` | `e7ac08ca6991d5cf9b28dfbd73af59193bafc4ff3c88d2a4ec79c3b56c25962f` | 19.18 |
| `NativeSelectedStageChainMaslovGeometryBoundary` | `940e562946055fd526fd9e6b81f9a67beaa10f9c5c95b2da0665df69cfc95d88` | 7.03 |
| `NativeSelectedStageChainMaslovGeometryNative` | `aac0b4c6487440a57696487dfbae82515efeae94ffc47f72ba9ca0c7a12fcf35` | 23.6 |
| `NativeSelectedStageChainMaslovGeometryAudit` | `134abfd097cf7fccf79a9b0d0ae4f2b9711ac1ecd47695eafafa08feb0e31c50` | 14.01 |

## Remaining consumer obligations

The original retained Fredholm constructor must supply the geometric readouts and common full-chord normalizations and relate their angles to the same original selected derivative at the unchanged weight. This geometry package does not assume or prove base retained inverse existence, Newton correction, a smooth gluing collar, or a full bubble tree. Its native endpoint is an actual closed-class identity with geometric hypotheses; the proper-stage analytical consumer is separate.
