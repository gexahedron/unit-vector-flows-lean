# Ordinary coherent continuity and retained index attachment

## Verification state

This contribution claims exactly `gluing-smoothness--stage-coherent-native-continuity` and `local-index-gluing--stage-coherent-recovered-index-two`. Both actions remain **Open pending strict compilation and audit acceptance**. The implementations, their actual coherent-family applications and the expanded exhaustive audits have independent mathematical source review. No completed proof status follows from source review alone.

The original nine-root verification at proof source `2af0946dcad300c3b0d07c6f44fa0e3446d24e5b` stopped at `NativeOrdinaryCoherentIndexClass`: deprecated simplifier names and a dependent conditional failed the strict check. The two proof bodies were repaired with explicit case splits; their statements are unchanged. Run [47703936996](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47703936996) accepted no owned root and preserved 2,539 successful project modules for subsequent exact-source replay.

The expanded thirteen-root run [47711063234](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47711063234), at proof `9848dfb4319c99311c4b874f213f0d81ad2bf342`, accepted `NativeOrdinaryCoherentIndexClass` under the strict settings. It then stopped at `NativeOrdinaryCoherentIndexProjection` because the projection lemma unnecessarily included `[DecidableEq V]`. The revised statement explicitly omits this unused instance; its class-addition conclusion and all required hypotheses are unchanged. The linter remains enabled. The authenticated evidence archive records this failure, and its checkpoint contains 2,540 successful project modules. The complete revised scope still requires a successful compiler run and both exhaustive audits.

Run [47712396357](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47712396357), at proof `45a7087dd60665586c1722a5b39668254f109d6b`, again accepted `IndexClass` and then rejected the placement of `omit` between the projection theorem's documentation comment and its declaration. The omission command now precedes the documentation block. That exact command/documentation syntax was checked locally with Lean 4.36.0 and warnings as errors; the full projection theorem and complete thirteen-root suite still await the next hosted verification. No mathematical premise, proof body, linter, or audit requirement was changed by this syntax repair.

The coherent producer is published in [commit bdbf664](https://github.com/gexahedron/unit-vector-flows-lean/commit/bdbf664a9277424ff3720dadd6349fb0d7652449), under `JainFirst/Unconditional/StageCoherentCorrections/`. Its `K.toGeneral` is definitionally `K.family`, and its `continuous_pairSourceCoordinates` uses the exact original retained twisted source gauge. The new application modules consume those actual declarations. No substitute family is defined.

## Full compactified-map continuity

The original four continuity implementations establish the physical readout route:

1. The restored tube agrees with its original retained preglue, axes and transport matrices. Its selected exterior-corner twist removes the moving model-chart choice from the physical readout.
2. The norm-continuous fixed-source value reader agrees almost everywhere with the actual twisted displacement. Continuity extends that equality to the closed strip; density gives a uniform estimate on the entire compactified square, including both end paths.
3. This estimate and the joint physical tube map carry local continuity of the original fixed-source zero coordinates to compact-open continuity of the literal recovered maps.
4. The native-strip topology and original quotient map give continuity of the same strips and their nonstationary translation classes. The closed-ray theorem restricts to the open ray used by local fullness.

`NativeOrdinaryCoherentContinuityApplication` discharges the source-coordinate premise directly from the published producer. For every actual `K : StageCoherentCorrectionFamily S A` and every original carrier member, its literal `K.toGeneral.nativeStrip` maps are continuous on the original closed ray and on every later closed or open ray. The original threshold does not have to increase for continuity.

Public actual-family applications, in `JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily`:

- `continuous_nativeStrip_map`
- `continuous_nativeStrip_map_on_ray`
- `continuous_nativeStrip_map_on_open_ray`

The base stage is included. No continuity of arbitrarily chosen moving model charts or of the literal selected twist is assumed. The tube region, nonzero offset, weight, frame, correction and full chords remain fixed.

## Full retained derivative index two at every original packet weight

The initial supplied-family implementation used the general relative-index law at the base. Reviewing the exact action revealed that this law is retained by a strengthened initial selector but is not a field of an arbitrary `OriginalLocalPacket`. The final actual-family result removes that additional premise by using the weaker law already present in every original packet.

`NativeOrdinaryCoherentIndexProjection` projects the actual graph polygon-class addition to every literal `localBaseStrip`, using one fixed original vertex projection, preservation of both labelled boundaries, and `Strip.polygonClass_naturality`.

`NativeOrdinaryCoherentIndexPacket` then uses the packet's existing `TrineSpatialFiniteChainIndexAdditivity`:

1. A stationary strip has equal complete end chords and zero labelled class. Applying the same chain law to that strip and two identical copies gives `n = n + n`, hence its certified native index is zero at the same weight.
2. Moving and stationary factors are identified with the exact native indices of the caller's unchanged retained product family `Q`.
3. Class addition projects to every vertex. The retained finite-chain law gives addition of those local indices, and the product theorem sums them to the full derivative of the same `Q.chart` at the same `Q.center`.
4. Proper stages use the existing selected-section relative-index formula, with the original signed class identity making the source-minus-chain defect zero.
5. The supplied family's invariant-neck theorem gives one common later neck on the complete original carrier. Finiteness and both representatives' full indices equal to one follow from the original packet and regularity, without restricting to a newly assumed index-one subcarrier.

The actual coherent-family applications consequently require **no additional relative-index law or relative-weight cap**. They apply at every original packet weight admitted by the action. The existing more general relative-law APIs remain available, but are not extra premises of these final applications.

Principal public theorems, in `JainFirst.Pairwise.NativeOrdinaryCoherentIndex`:

- `exists_packetFullDerivativeIndexTwoNeck`
- `exists_coherentFullDerivativeIndexTwoNeck`
- `exists_coherentFullDerivativeIndexTwoOpenRay`
- `constructedCoherent_exists_fullDerivativeIndexTwoNeck`
- `exists_coherentFamily_with_continuity_and_fullDerivativeIndexTwo`

The last theorem uses the actual published constructor once at the caller's retained source threshold and phase slices. That one `K` has full-map continuity on its original closed ray and full index two past a common later neck. Its packet, weight, frames, phase slices, zeros, recoveries and base product charts are unchanged. Its proper/base derivative conclusion matches the native local-fullness input directly.

## Exact intended audit scope

The revised scope is **13 fresh roots: 11 implementation modules and two separate exhaustive audits**. The public inventory contains **49 heads: 43 theorems and six definitions**.

| Audit | Implementation origins | Required public heads | Theorems | Definitions |
| --- | ---: | ---: | ---: | ---: |
| Continuity | 5 | 23 | 18 | 5 |
| Index | 6 | 26 | 25 | 1 |

Each audit directly imports every owned origin publicly and with `import all`, checks each required public declaration's actual origin and kind, and enumerates every private and generated originating declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed recursively. The audit checking procedures are unchanged; their origin and public-head inventories are expanded. These counts describe the source-reviewed audit, not a successful execution.

## Paper correspondence and remaining scope

The manuscript's ordinary boundary calculation uses full-index-one representatives and full-index-two glued strips, and uses the compact-open topology on the compactified strip. The native matching order is left `middle -> output`, right `input -> middle`, retaining the repository's orientation convention.

Independent reviews found no manuscript correction needed for these arguments. The stronger packet proof also resolves the difference between the initially selected-weight route and the action's broader original-packet hypothesis form; the action is not weakened to obtain its index result. Injectivity, local fullness, boundary collars, compactification, the weighted square identity and the final conjecture retain their separate obligations.
