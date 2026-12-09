# Disc-face index: next-consumer diagnostic

**Conclusion:** `local-index-gluing--disc-face-index` still needs an actual attachment from the **same chosen disc smoothing** to its **retained full strip derivative**. The endpoint work makes its component inputs available; it does not turn the remaining assertion into a purely arithmetic composition. There is, however, an already formalized relative-index route that can substantially shorten the proper-stage case.

This is a read-only source review at repository HEAD `589f9fc15ac9b3eb467b07df12a01813953ac854`. No Lean compilation, tracked edit, status change, or gluing implementation was performed. At that original checkpoint, endpoint final-source acceptance remained pending Ordinary and the exhaustive audit; the subsequently completed endpoint validation is recorded in the [final endpoint evidence](../../graph-disc-endpoints.json). Exact reviewed source hashes and the complete frozen node are recorded in the [companion diagnostic](disc-face-next-bridge.json); its canonical node SHA256 is `4d89e7b4634a7c20b59e9d795595a89e7f89ffb62dd1e3683204d29d90a481ab`.

## Exact target and available components

The node asks for full Fredholm index two for every genuine native smoothing of a stationary-main Maslov-two face, for the same local datum S or selected ordinary datum P(s), complete chord paths, original positive weight and retained physical derivative. The smoothing is supplied by the same correction family; existence of a native recovery is deliberately outside this node.

| Existing source/head | What it actually supplies | Remaining distinction |
|---|---|---|
| `V2/Analysis.lean`: `StationaryOperatorRegularity`, `StripIndexRealization` | Stationary full index zero; a **nonstationary** translation slice lowers an already realized full index by one. `not_stripIndexRealization_zero_orbit` explicitly rejects the stationary zero orbit. | These are contracts and a bookkeeping obstruction, not disc smoothing constructions. |
| `V2/DiscEndpoints.lean`, `Floer/RoundDiscEndpointChart.lean` | The same actual representative, CR residual, full derivative index n+2, normalized one-marked derivative index n, and actual endpoint evaluation onto its kernel. | No completed strip operator at a smoothed map occurs in this contract. |
| `Native/GluingNodalMatching.lean`: `fixedEvaluation_regular`, `nodalPair_regular` | Restricting one regular evaluation subtracts n; node matching has index sum minus n and supplies a bounded right inverse. | Abstract nodal matching is not identified with a retained smoothed strip section. |
| `Native/BlockG3DiscInverse.lean`: `discEndpoint_equationEvaluation_inverse` | Directly from the original endpoint acceptance, a bounded two-sided inverse for the actual normalized disc equation **and its actual evaluation**. | This is useful concrete composition after the endpoint work. It stops before the smoothing operator. |
| `RoundGraphRelativeSpatialFredholm.lean`: `exists_roundGraphRelativePair_uniform_fredholm_spatialSectionCharts` | Actual full strip sections and Fredholm derivatives on an original common weight interval, with the physical map, tube and full chord ends retained. | Fredholmness alone does not compute index two from a disc face. |
| `DiscRiemannRoch.lean`; `Caps/Excision/AssemblyIndex.lean` | Disc index rank+Maslov; selected polygon-plus-end-cap excision and the capped disc index. | The latter uses `SelectedLocalModel` for arity n≥2 and specified cap operators. It is not the unary stationary-strip/disc plumbing comparison. |

Numerically, raw nodal matching gives **0+(n+2)−n=2**. After the genuine two-direction disc normalization, the node-matched operator instead has **0+n−n=0**. Recovering full smoothing index two requires the actual geometric parameter/gauge and completed-operator comparison. Treating either arithmetic calculation as that comparison would skip the node's principal obligation.

## The useful newer reduction for proper stages

`Pairwise/NativeSelectedStageRelativeIndex.lean` proves

`nativeSelectedStage_chart_index_sub_eq_maslov`

for the literal derivatives of `selectedSection G φ P hw hs g` and a same-ended reference `u0`, on the unchanged supplied `StageWeight` domain. It quantifies over any actual strips and does not assume regularity or an expected index. `MixedStageDiscClassDifference.lean` supplies the exact signed-class readback, both original-label insertion identities, and `mixedStageClosedDeterminantMaslov_disc`, with positive Maslov sign on either boundary.

Consequently, for s≠∅, the following would finish the numerical native index application:

1. Prove for **the actual recovered correction** that `g.polygonClass - u0.polygonClass` is the insertion of **the same attached disc's full integral class**, on its original lower or upper label. A generic existence of some two-disc decomposition does not identify that attached disc.
2. Use full index zero for the **same retained selectedSection** of the stationary reference. The node already requires this normalization; an unrelated stationary operator would not suffice.
3. Apply the retained relative-index theorem and the disc-insertion Maslov identity, then the original fibre's Maslov-two fact.

This route avoids a fresh analytic smoothing-index theorem once those exact geometric inputs exist. The actual correction-class surgery is not provided by the reviewed endpoint or collar interfaces. `BlockG2GhostClass.constantStripBubbleClass_eq_disc` computes the class of the **nodal configuration**, not the class of a recovered native strip. `BlockGPointwise.constantStripBubbleGluingAcceptance_of_pointwise` explicitly takes the latter native map/class realization as a hypothesis.

The relative-index theorem explicitly requires s≠∅. It does not cover P(∅), and the all-required-Q node must retain that limitation. The local-S theorem `exists_trineHeight_family_uniform_recoveryNativeIndex` is genuinely about supplied exact native recoveries, but of the retained **two-isolated-strip correction**, with two original index-one components and their sewn class sum. A stationary main and a compact disc cannot be substituted into those types. The inspected older pair-dependent relative theorem also chooses a small weight interval after the two strips; it cannot silently replace the already retained δ.

## Exact bridge to build next

Keep the original datum, branes, complete chords, δ, stationary reference, selected disc endpoint and chosen correction packet together. For each supplied native `g` whose full compactified map equals that packet's physical map, prove index two for the actual derivative of **its retained full section**. Either derive a genuine completed-operator/excision comparison with the normalized nodal problem and actual smoothing directions, or establish the signed class-surgery identity and use the existing retained relative-index theorem wherever its scope applies. Do not select a replacement strip, chart, frame, weight, disc class or stationary reference to get the conclusion.

`NativeEndGluingAcceptance` and the older `EndGluingAcceptance` are acceptance predicates, not constructions of this bridge. In particular, the former already places its collar in `OneDimensionalPolygons`; using that target to justify the index needed to construct the collar would be circular. Native correction existence, quotient collar topology, uniqueness/coverage, and compactification are separate obligations and are not requested by this index node.

## Paper correspondence

The inspected paper's analytic-foundations paragraphs state: rigid strips have full index one and are quotiented by longitudinal translation; one-dimensional quotients of full-index-two strips have broken-strip and Maslov-two disc ends; one-marked minimal discs have dimension dim L and zero-dimensional point fibres. These conventions agree with the exact native contracts. No paper correction is indicated by this narrow review. What remains is the native attachment of the standard smoothing-index argument to the retained objects, not a conflicting index convention.

## Source inventory

Full hashes are in the companion JSON. These are source-review records, not new kernel receipts.

| Source | SHA256 prefix |
|---|---|
| `blueprint/milestones.json` | `a656d8daf1015f78` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `c98555c82b9cb6a8` |
| `JainFirst/NativeInterface/V2/Analysis.lean` | `91b4f1d05d6dbf55` |
| `JainFirst/NativeInterface/V2/Strips.lean` | `bc064ab1bd1f6c58` |
| `JainFirst/NativeInterface/V2/Boundary.lean` | `4b8fcb16ac5810dc` |
| `JainFirst/NativeInterface/V2/Gluing.lean` | `d15617822744ce82` |
| `JainFirst/NativeInterface/Boundary.lean` | `eee4d1689205eb2e` |
| `JainFirst/NativeInterface/V2/DiscEndpoints.lean` | `1bf37065029f7f71` |
| `JainFirst/NativeInterface/V2/OrdinaryStripIndex.lean` | `d46e2b4a1a0744d5` |
| `JainFirst/Floer/RoundDiscEndpointChart.lean` | `7e2fae08c812af81` |
| `JainFirst/DiscRiemannRoch.lean` | `90f1457b1775cc5a` |
| `JainFirst/Unconditional/Polygon/Caps/Excision/AssemblyIndex.lean` | `a20ae52902f8693a` |
| `JainFirst/Native/GluingNodalMatching.lean` | `938866061db8f358` |
| `JainFirst/Native/BlockG3DiscInverse.lean` | `09680114598fc8c9` |
| `JainFirst/Native/BlockG2GhostClass.lean` | `91bb0b4988c1e52f` |
| `JainFirst/Native/BlockGPointwise.lean` | `8238e83e8de9fec5` |
| `JainFirst/Floer/V4/PairExistence/RoundGraphRelativeSpatialFredholm.lean` | `148a72de8f48a097` |
| `JainFirst/Pairwise/NativeSelectedStageRelativeIndex.lean` | `308e196d16de0263` |
| `JainFirst/Pairwise/MixedStageDiscClassDifference.lean` | `b6a256b8e43a4262` |
| `JainFirst/Unconditional/StageRegularity/Stationary/Main.lean` | `ccb5a861fe1f843f` |
| `JainFirst/Pairwise/TrineSpatialGluingNativeIndex.lean` | `5506d9c566dd051f` |
| `JainFirst/Pairwise/TrineHeightGluingNativeIndex.lean` | `7416786e47b3e858` |
| `JainFirst/Pairwise/TrineSpatialIndexHeightNativePair.lean` | `ff043a974f34ce73` |

## Subsequent upstream interface check

After integration of main `7f285c6117f1d405b2128c86d69c6a5912d87894`, the public statements of the new `NativeSelectedStageBubbleClasses`, `NativeSelectedStageBubbleIndex`, and `NativeSelectedStageBubbleGeometry` modules were inspected. This was an interface-scope check only, without reviewing or recompiling that contributor's proof.

`nativeSelectedStage_chart_index_eq_principal_add_boundary_maslov` now packages the proper-stage index calculation directly for a finite sum of boundary-disc classes, on the same retained `selectedSection` derivatives. It explicitly requires the geometric input `hClass`: the original source strip class equals the same principal strip class plus those inserted original disc classes. The class-sum heads also take this equality as an input. Thus the new result shortens the application once the same corrected smoothing's actual class-surgery equality is available; it does not supply that equality. Its index statement still requires a nonempty stage and the supplied original `StageWeight`.

The Geometry heads compute area/Maslov costs and recognize a Maslov-two component as a nonconstant disc for **supplied** `StableDiscComponent` objects. They do not construct a disc correction, identify a recovered strip's class, or attach its retained stationary reference index. The diagnostic's missing geometric bridge and base-stage limitation therefore remain unchanged. The open consumer record was compared verbatim and is unchanged.

| Newly inspected public-interface source | Exact SHA256 |
|---|---|
| `JainFirst/Pairwise/NativeSelectedStageBubbleClasses.lean` | `e3cd6312296219810804c57c4daf59d1ab0dabf879bdd8f0a987b65f84104721` |
| `JainFirst/Pairwise/NativeSelectedStageBubbleIndex.lean` | `45a205ee66f399e932d33fb5d4d433b81e2519047ccda3cb50b5b9c810008d1d` |
| `JainFirst/Pairwise/NativeSelectedStageBubbleGeometry.lean` | `a6816b9fcb3f3fe9178b29213e08fd6f03e2a6d9c10880cc8774518eb710fba5` |
