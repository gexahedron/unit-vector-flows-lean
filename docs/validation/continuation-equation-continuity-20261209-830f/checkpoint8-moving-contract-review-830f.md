# Moving-family mathematical contract review

**Result:** no mathematical contract mismatch found in the reviewed moving route. This is an independent source review, not Lean acceptance; the complete hosted build and fresh axiom audit remain pending. No source was modified for this review.

Reviewer: `/root/gap_scout`. Implementation reviewed: `/root/equation_transport`. The ten modules below were read in full. Supporting original definitions and the actual jet/readout attachment were checked at the recorded hashes. The checkpoint8 notation repair in `MovingJetsFixed` and the exact fixed-space goal repair in `MovingSourceGauge` are included.

## Original contract

Two exact source comparisons pass. After renaming only `paperAdmissibleFrames_moving` and replacing `PaperAdmissibleFrames` by `PaperContinuousFrames`, the theorem headers are byte-equal. After replacing only `MovingBreakingFramesOf` by `MovingContinuousFramesOf`, the `selectedMoving` branches are byte-equal. The comparison retains the original weight, selected family, moving lower and fixed upper branes, start and finish collar coordinates, zero Hamiltonian datum and all surrounding original problem parameters.

## Mathematical findings

### 1. Signs and directions

Negative uses u: Strip P x y with w: ContinuationStrip input x, seam -R/2, u(s+R) on the negative exterior, and w(s) on the central exterior. Positive uses u: Strip P y x with w: ContinuationStrip x output, seam +R/2, w(s) central and u(s-R) positive exterior. The forward Bool selects the same original start/finish branes and collar coordinates in both cases.

### 2. Coherent original witnesses

Fixed transports, compact carrier, coefficients, readout and physical clock are chosen before neck R. Rotation fields and their literal formula are chosen together. Frame, feature and plane certificates come from the same existential witness. This supplies a coherent member of the original NegativeMovingFrames/PositiveMovingFrames type, as the original MovingAssembly contract permits; it does not assert continuity of every arbitrary old selection.

### 3. Full physical first jet

movingTransportFeatures includes full ambient position ((Complex x (Vec3 x Vec3)) x (D -> Vec3)) and the same transport matrices. Ambient bounds, certified transport derivative estimates, genuine endpoint jets and exact exterior identities produce the full value-plus-operator derivative jet, including the planar direction. The final physical feature readout includes the original length, width and taper clocks and their complete physical derivatives.

### 4. Physical gauge and tube

MovingSections starts from the same fixed-brane tube, preserves full nonlinear displacement naturality, applies the original negative tapered planar pullback and original positive pushforward, and retains the actual moving lower and fixed upper boundary tracks. Native principal coefficients, zeroth residual and offset are identified with the same physical tube; the offset is not silently discarded.

### 5. Original source planes and weight

MovingTraceFamily records equality to the exact original weighted tube source planes. Common compact side carriers give one smooth projector per original brane; the projector is idempotent and fixes exactly those planes. The resulting ContinuousWeightedSourceGaugeFamily uses those original planes, the original delta and p=4 source realization, both inverse and forward fields and first derivatives, with identity at the base neck.

### 6. Paper premises discharged

The intermediate uniform-jet hypotheses are proved for the actual family. MovingPaper derives zero Hamiltonian from retainedData_hamiltonian_zero, end jets from the original transverse Lagrangian branes and published end-rate witness, and fixed continuation derivative bounds from published end levels/chords and the original full ambient bound theorem. No hJet, projector, gauge-continuity, background-continuity or offset-continuity premise is added to the original paper theorem head.

### 7. Same ball original equation

MovingClass chooses one original admissible T for each matched pair and provides, at each base neck, one actual G valid for every proof hdelta of nonnegative weight. HasLocalGaugeNativeC1 concerns one positive closed source ball, the same nonlinear section and tube, full Frechet derivative continuity and the actual compactified native map. The original framework assumptions remain; this is one action, not an unconditional proof of the whole conjecture.

## Literal moving geometry

For negative breaking, the raw source pieces are the original `u : Strip P x y` and `w : ContinuationStrip input x`; the seam is `-R/2`, with `u(s+R)` on the negative exterior and `w(s)` on the central exterior. For positive breaking, the pieces are `u : Strip P y x` and `w : ContinuationStrip x output`; the seam is `+R/2`, with `w(s)` central and `u(s-R)` on the positive exterior. These are the repository’s original endpoint conventions. The forward and reverse moving directions use the same original start/finish collar data.

The physical planar gauge uses the original pullback by the negative tapered clock. The retained physical readout restores the positive tapered clock, including its s and t derivatives through the full chain rule. The complete ambient feature contains the planar complex coordinate and all sphere coordinates; it is not reduced to a sphere-only estimate. The full fixed end jet is obtained from the published endpoint derivative estimates, with end orientation `!positive` matching the actual physical tail.

`exists_uniformMovingSections_natural` preserves the full fibre map law. The frame, nonlinear tube, feature maps, boundary plane equality and formula certificates are tied to the same witnesses. Common compact side carriers support actual retraction projectors whose fixed spaces are proved equal to the exact retained source planes, and these projectors produce the weighted source gauges and their six norm-continuous fields.

## What remains a hypothesis and what is supplied

The generic jet and equation attachment lemmas explicitly state endpoint and regularity inputs. The final moving paper theorem supplies them from existing original brane, transversality, end-rate, end-chord and full ambient derivative results. In particular, the final theorem does not retain an assumption of the target jet continuity, projector continuity, source-gauge continuity, equation background continuity or offset continuity. The original admissibility and paper-framework assumptions remain unchanged.

The final conclusion selects one coherent original family for each matched pair. At each base neck it supplies a genuine source gauge family and the complete local nonlinear C1 conclusion on a single positive closed ball, with the original weight, equation and native tube. The older selector is untouched. The construction does not assert that every arbitrary older existential selection was already continuous; the original `MovingAssembly` contract explicitly permits a coherent reselection for this action.

## Source binding

| Reviewed peer file | SHA-256 |
|---|---|
| MovingSpliceFormula.lean | `7b3f1eedb72cddeeb1f5560bac9fa9c1b3b2ec0b942d9295650508b335c80ab3` |
| MovingSections.lean | `05ddfeeb2b8ebf3f55948d63ee668691f049e67e61db7cb99167da1fc192dcd4` |
| MovingCanonical.lean | `52b759e5be874ed7981c8d83005283c48534e2a83e3bf6a4732bd8c6809eec39` |
| MovingContinuity.lean | `8d396a5d12b8f92f822b32492bf2e1acb24d8b589592ea297084f0df15643d72` |
| MovingJetsBound.lean | `4a25307d7987f6eca93ca5f3aa7f4066d600cecaaf2ea1feb2c4833533366148` |
| MovingJetsFixed.lean | `e7d1bdfb1de52079fe4366a0ac4d09dde95336af06a37f85fc49f554ea3d86f6` |
| MovingSourceGauge.lean | `e29728e7d15013457f1f98b491f0744c101a7eefd295d765b49eb051f4c5f2bf` |
| MovingEquationContinuity.lean | `e2c790558ad8779cca2c84323f21737d23e1be09e168a82474121eefdefb393e` |
| MovingClass.lean | `ebeabe1dc64d282b040c2bd7d8023f2e41a78997a18f8b12cda447a70d6c7309` |
| MovingPaper.lean | `7ae042387805cddb35859d7aef66792155605ac06ba4c475e7607c2a42d227a8` |

`MovingSourceGauge` changed once during the review. The final version was reread and compared with checkpoint7. Its only changes spell out the fixed-space conjunct in the two Boolean branch `change` goals; the same original planes, projectors and witnesses remain. The initial and final hashes and all supporting file hashes are recorded in the accompanying JSON.

## Validation boundary

This report does not certify kernel acceptance, successful fresh compilation, or an axiom audit. Checkpoint7 still has unrelated and local compiler errors, which are being repaired in checkpoint8. Root separately reviewed the equation-chain modules. No mathematical paper mismatch was identified in this moving-family route, and no paper edit is warranted by this review.
