# Independent native compiled-contract and actual-origin audit review

## Result and scope

PASS for the actual compiled public contracts and exhaustive owned-origin recursive-axiom reconciliation of native producer run 48491437790, attempt 1, job 148963036083. I read all 26 actual fresh PUBLIC type renderings and all 13 actual fresh CONTRACT body renderings against the eight reviewed implementation sources. The declared mathematical contracts match. This review does not substitute for reception of the original producer artifact, archive membership/receipt joins, or complete compiled-facet validation. Those are a separate pending reception step. It does not change action status, publish a merge, or validate a different source head.

## Immutable runtime and original evidence binding

- Repository: gexahedron/unit-vector-flows-lean; producer draft PR 197.
- Head: `206143bd1b3f29489196de7ed6fd1befb40ff8f9`; tree: `525a3a97965761fee93531b9a2c432d69aa2f69b`.
- Actual printed GITHUB_SHA and GITHUB_WORKFLOW_SHA: `c41f1b3bddb5087bc5145c50afadb8eab9560af4`; frozen BASE_SHA: `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`.
- Owned source: `d1f2f34a1bda808ded2f31bf1017f7e442c1800c`; static-v9 blob `26452983efd3d475c43ca2f9964cf03dc2d2c648`, 64,029 UTF-8 bytes, SHA256 `e3d5ed7081894ce87ddc66fd14fc1a2de764949d23f024acd7cccc08592c9247`.
- Actual plan source_commit is c41f1b3b…; action `continuation-maps--breaking-native-continuity`; whole_project=false; exactly 110 roots and singleton owned Audit. All 110 source names and SHA256 values match static-v9.
- Actual FRESH:true and 110 distinct strict compiler invocations match that exact root set. Every strict invocation uses `-DwarningAsError=true -j1 -M10000`, ABI/toolchain path `46bc52e7df9951794fac271d46a5013a`, and `.lean-ci/runs/1796887517068855193/strict`.
- Original full job log was retrieved once, then preserved as exact UTF-8-safe ordered chunks: 1,985,020 bytes; SHA256 `8e3fe52c5bfb038a0a6d95205733b0b27edd8cbc49a53e703f6004df61d8fbec`. Ordered chunk manifest `31e87a978a999ba95e47161151d7aa1fe3321f44` gives all ten blobs. No bytes, line endings, or records were omitted or rewritten.
- The fresh Audit command is original log line 3691, followed by the complete fresh marker batch at lines 3692–3864, ending 08:05:30.3770474Z. The separate incremental batch is at lines 1386–1558. All 173 kind/raw-JSON payload pairs are byte-identical across the batches; the fresh attribution rests on its own strict compiler command, not on that equality.

| Evidence | Git blob | UTF-8 bytes | SHA256 |
|---|---|---:|---|
| fresh-audit-original-command-and-records.log | `8bb9abdefcae9b2712de869985d652a71c4e9842` | 120451 | `d538ac192767e3ebe9ae567eba2e475f96c5541687efa00a089d23462c8a6d04` |
| fresh-audit-records.jsonl | `9454156b9bedb5184351854d5bdcb49cb87bd06a` | 114769 | `0084606296dd0886190b94125bf993f9dd40bf52a4c2babb57230f38a58dab85` |
| plan-as-printed.json | `ccde5917c9e848efa24a5ac84286919b42301f1e` | 34711 | `5784c880bad0a80b710186f9ca8f689aae24a7fa6c7f539008d14a6f782bdcac` |
| audit-reconciliation.json | `8dae838ffc548df4f54c74781bca2535906f788d` | 27577 | `b674df55fe2dc6bb46049edc20b53fc1e66979ceba7e1bc0f3658c41f35bde61` |
| runtime-observations.json | `ac74ddf00e786bd0af5a505b9d41bbcb5b7b2cf0` | 98174 | `8097400ff876c6c132255d26acc21f9eaf7de3fd76c48a6e7f42a0a09d15b2da` |

## Exhaustive reconciliation

The marker prefixes are `CONTINUATION_NATIVE_CONTINUITY_PUBLIC`, `_CONTRACT`, `_AXIOMS`, `_ORIGIN`, and `_TOTAL`. The actual fresh batch contains 26 PUBLIC, 13 CONTRACT, 125 AXIOMS, 8 ORIGIN, and 1 TOTAL records. Required kinds are 13 definitions and 13 theorems, with no required inductive. Actual-origin totals are 57 theorem declarations and 68 definition declarations: 49 private/unexported and 76 nonprivate/exported. The number 125 is observed and independently reconciled from all actual AXIOMS rows; it was not an invented expected count.

| Actual origin suffix | All declarations | Private | Exported | Required public | Required theorem | Required definition |
|---|---:|---:|---:|---:|---:|---:|
| Core | 1 | 0 | 1 | 1 | 1 | 0 |
| Interfaces | 21 | 2 | 19 | 7 | 1 | 6 |
| Families | 67 | 29 | 38 | 8 | 2 | 6 |
| Paper | 9 | 3 | 6 | 1 | 0 | 1 |
| EquationAdapter | 6 | 4 | 2 | 2 | 2 | 0 |
| RetainedAdapter | 7 | 4 | 3 | 2 | 2 | 0 |
| PaperAdapter | 5 | 3 | 2 | 2 | 2 | 0 |
| CoherentAdapter | 9 | 4 | 5 | 3 | 3 | 0 |

All 125 unique actual-origin declarations, including private notation/macro/unexpander definitions, local instance helpers, generated proof/equation/congruence declarations, and the generated match declaration, are included in the original audit/reconciliation. The enumeration uses actual module ownership. In particular, the CoherentAdapter origin includes these two generated equation declarations outside the owned namespace prefix:

- `JainFirst.Unconditional.ContinuationCoherentCorrections.PhysicalPhaseGaugeNeighborhood.originalInclusion.eq_1`
- `JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion.eq_1`

Every actual declaration's recursive axiom set is a subset of exactly `propext`, `Classical.choice`, and `Quot.sound`; the origin/global unions equal that allowed set. Every private/exported/required count, ownership/kind join, required PUBLIC-to-AXIOMS type-fingerprint equality, and CONTRACT-to-PUBLIC definition/owner join passes. All actual required types and bodies are closed, nonempty renderings with no omission marker `⋯`.

Numeric JSON tokens were parsed losslessly with the reviewed root verifier's parser. Fingerprint tokens remain exact decimal strings, and counts were reconciled using BigInt. No token passed through JavaScript Number for comparison. The Audit does not hard-code expected numeric fingerprints or expected definition values. These Lean Expr fingerprints are cross-checks of repeated compiled records; they are not SHA256 hashes of source/pretty text. Semantic agreement is established by reading the actual compiled type/body renderings against the source bound to this toolchain, runtime, and fresh command. This review does not attribute a blanket unsafe/partial-declaration check to the native Audit, whose code provides the checks described above.

## Original source/contract continuity

Read-only retrieval from original proof commit `4c01f80a336faaa1e3c1e8a994e189539d2487dd` confirms that Core, Interfaces, Families, Paper, EquationAdapter, and PaperAdapter are byte-identical to the actual compiled sources. RetainedAdapter differs only in the moving-section notation/variable block: unused local `Target`/`IM` aliases were removed and their literal ambient/model expressions supplied in the same variable types. The prefix before that block, suffix after it, and both theorem headers/proof bodies are byte-identical. The displayed compiled moving type retains the full product model and original moving ambient.

The three CoherentAdapter theorem headers were compared to authored contract blob `81d5e0ca6b2055a73f41a5940fbb37e05960a7c1`. The first two are byte-identical. The third differs only by the unused shift-family binder `i` → `_i`, and is exactly equal after that alpha rename. Its later proof-only elaboration/cancellation/composition repairs have not changed the hypotheses or conclusion.

| Compiled implementation | Git blob | UTF-8 bytes | SHA256 |
|---|---|---:|---|
| CoherentAdapter | `10bbef4402130f792475cb6dfcd572984fad136f` | 11895 | `5bf0f8c573ab5b35e267bdf0ef19f7d752ff2127099899c240bcf24b975edfe1` |
| Core | `8038f82647bc7fe5a9e2a21e3c138ba3d63639af` | 2162 | `29bb1c737aa01fb20b49801448713dfdbb9a2b5f78b56778136d0775e591050e` |
| EquationAdapter | `ec10f07f583a5874d32a8243a639b2ecd7b958a1` | 4759 | `12f622161dd84e34ce6ad7cbd437c4b0f658cb4833535d55f048b4abd6fbaef4` |
| Families | `57ea20c8338e727b9d57b4c57fb416580ed5fa40` | 10671 | `a58bb7fc4c15962885e49c5d123f4f83dc6b2b2881a92e269a583febd1f4cf20` |
| Interfaces | `47cc6420dd0d90976a74d5c5539508cb0372ac9e` | 6824 | `20c8c15947edd30af00211ad764be0eb697ee1ade2818430f963883ee8a6d4d1` |
| Paper | `7642fddf6bf4f01f3be92d57532374ae85b731ca` | 3883 | `ca16e753a0ccf50f7d014afc9d2fec92739f9d34c3d7469909b756053a63f0d0` |
| PaperAdapter | `e5db63e00393576ac3fc608baa17727536f0a653` | 5143 | `ca9e163ea48cf0e102510dcbd39700397723abf527f366bcdcc033ddbdb4acb8` |
| RetainedAdapter | `3617e3c39e585b35e7f2e9d61e30ca2b45a852a4` | 6293 | `770ed82d982bdfcc12be7cbb9e3327f570ce1269a30a163d9485a6c1308020e4` |

## Complete per-head semantic findings

All names below are in `JainFirst.Unconditional.ContinuationNativeContinuity`. All fingerprints are exact decimal token strings. A body fingerprint is present for each of the 13 definitions; the 13 theorems have no required CONTRACT body marker.

### continuous_of_local_regional_coordinates

- Owner: Core; kind: theorem.
- Actual type fingerprint: `1811076066`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3692.

The conclusion is Continuous f on the same entire P. Each p keeps its open U p, base membership, original coordinate p, regional membership, and exact readout equality to f q.val. The coordinate assumption is only ContinuousAt at its own base; no later subdomain or replacement f appears.

### GaugeRegion

- Owner: Interfaces; kind: definition.
- Actual type fingerprint: `3630215810`; actual definition-body fingerprint: `863985179`.
- Original fresh PUBLIC line: 3693; CONTRACT line: 3694.

The body is the full set of gauge-neighbourhood/source pairs whose transported state belongs to the original tube.region. It contains no substitute closed ball, radius, or extra state selection.

### regionalReadout

- Owner: Interfaces; kind: definition.
- Actual type fingerprint: `1664424335`; actual definition-body fingerprint: `1210635394`.
- Original fresh PUBLIC line: 3695; CONTRACT line: 3696.

The body is exactly (T q).map of the given gauge sourceEquiv applied to the supplied state. The target is C(ChordInterval × ChordInterval, M), retaining the complete compactified map.

### RegionalReadoutContinuous

- Owner: Interfaces; kind: definition.
- Actual type fingerprint: `2320598927`; actual definition-body fingerprint: `971934387`.
- Original fresh PUBLIC line: 3697; CONTRACT line: 3698.

The body is Continuous (regionalReadout T G hδ), universally over its full GaugeRegion. It is independent of any chosen correction family.

### GaugeDomain

- Owner: Interfaces; kind: definition.
- Actual type fingerprint: `2024837306`; actual definition-body fingerprint: `1398008753`.
- Original fresh PUBLIC line: 3699; CONTRACT line: 3700.

The body is exactly parameter ⁻¹' G.neighborhood in the original P.

### carriedState

- Owner: Interfaces; kind: definition.
- Actual type fingerprint: `3307293973`; actual definition-body fingerprint: `904095921`.
- Original fresh PUBLIC line: 3701; CONTRACT line: 3702.

The body applies the inverse of the actual sourceEquiv at parameter p to state p. Only the membership proof is factored into a generated theorem; there is no new state or equivalence.

### SourceCoordinatesContinuous

- Owner: Interfaces; kind: definition.
- Actual type fingerprint: `1558551523`; actual definition-body fingerprint: `4170664700`.
- Original fresh PUBLIC line: 3703; CONTRACT line: 3704.

The body quantifies every original p and asks ContinuousAt of carriedState for gauges p at the same base p. It retains the supplied state, parameter, hδ, and gauge family.

### continuous_nativeMap_of_sourceCoordinates

- Owner: Interfaces; kind: theorem.
- Actual type fingerprint: `4143633786`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3705.

Continuous parameter, regional membership, local carried-state continuity, and universal regional evaluation imply continuity of the same literal (T (parameter p)).map (state p) on the whole P. The conclusion is not assumed as a premise.

### neckInclusion

- Owner: Families; kind: definition.
- Actual type fingerprint: `1520422039`; actual definition-body fingerprint: `975131979`.
- Original fresh PUBLIC line: 3706; CONTRACT line: 3707.

The body returns R.val unchanged with the composed lower-bound proof. The source and target are the original closed rays Ici N and Ici start.

### continuous_neckInclusion

- Owner: Families; kind: theorem.
- Actual type fingerprint: `999482952`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3708.

The theorem proves continuity of exactly neckInclusion hN for every supplied start ≤ N.

### TubeRayContinuity

- Owner: Families; kind: definition.
- Actual type fingerprint: `3251483040`; actual definition-body fingerprint: `3277686002`.
- Original fresh PUBLIC line: 3709; CONTRACT line: 3710.

The body universally quantifies the supplied N, start ≤ N, gauges, and states on Ici N. Given their original regional membership and SourceCoordinatesContinuous, it asserts continuity of the original tube.map/state on all of that closed ray, including N. It does not existentially increase N.

### tubeRayContinuity_of_regional

- Owner: Families; kind: theorem.
- Actual type fingerprint: `3548596579`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3711.

The hypothesis supplies whole-region readout continuity for every original base/gauge; the conclusion is the exact TubeRayContinuity predicate for T and hδ.

### NegativeRecoveryContinuity

- Owner: Families; kind: definition.
- Actual type fingerprint: `697847106`; actual definition-body fingerprint: `1812181502`.
- Original fresh PUBLIC line: 3712; CONTRACT line: 3713.

The body applies TubeRayContinuity to the supplied negative family's own frames on Ici T.start. It retains the input endpoint, Strip P x y orientation, weight, and state/gauge quantification of TubeRayContinuity.

### PositiveRecoveryContinuity

- Owner: Families; kind: definition.
- Actual type fingerprint: `715768973`; actual definition-body fingerprint: `2381324012`.
- Original fresh PUBLIC line: 3714; CONTRACT line: 3715.

The body applies TubeRayContinuity to the supplied positive family's own frames on Ici T.start. It retains the output endpoint and Strip P y x orientation.

### CompactRecoveryContinuity

- Owner: Families; kind: definition.
- Actual type fingerprint: `2892546732`; actual definition-body fingerprint: `3738879646`.
- Original fresh PUBLIC line: 3716; CONTRACT line: 3717.

The body is a conjunction over every supplied negative and positive matched tuple, using T.negative and T.positive directly. No matched pair or retained family is replaced.

### MovingRecoveryContinuity

- Owner: Families; kind: definition.
- Actual type fingerprint: `2756414752`; actual definition-body fingerprint: `2123201997`.
- Original fresh PUBLIC line: 3718; CONTRACT line: 3719.

The body is the same universal two-sign conjunction for the original moving family. W, forward, the full moving ambient/model, endpoints, and supplied T remain parameters.

### PaperRecoveryContinuity

- Owner: Paper; kind: definition.
- Actual type fingerprint: `4266519318`; actual definition-body fingerprint: `3140389851`.
- Original fresh PUBLIC line: 3720; CONTRACT line: 3721.

The body is the dependent match on all nine original PaperContinuation constructors. The first eight quantify every Hilbert parameter b with CompactRecoveryContinuity (T b); selectedMoving quantifies every c with MovingRecoveryContinuity (T c). The dependent retained-family type preserves the original moving direction and all constructor data.

### regionalReadoutContinuous_of_background

- Owner: EquationAdapter; kind: theorem.
- Actual type fingerprint: `575009791`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3722.

The type consumes Continuous (equationJetBackground W) for the same W and proves whole-region RegionalReadoutContinuous for any supplied original G. The source proof reads the actual source gauge and original tube maps.

### continuous_nativeMap_of_background

- Owner: EquationAdapter; kind: theorem.
- Actual type fingerprint: `2901344751`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3723.

The type retains the original P, parameter, gauges, state, regional membership, and local source-coordinate premise; only the original W background certificate supplies regional evaluation. Its conclusion is continuity of W.tube.map at the same state.

### compactRecoveryContinuity

- Owner: RetainedAdapter; kind: theorem.
- Actual type fingerprint: `3781159150`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3724.

The type consumes RetainedCompactIsContinuous T for the same supplied T and concludes CompactRecoveryContinuity T hδ. Its proof extracts the stored background at the original start and applies it to arbitrary supplied gauges.

### movingRecoveryContinuity

- Owner: RetainedAdapter; kind: theorem.
- Actual type fingerprint: `2041486894`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3725.

The type consumes RetainedMovingIsContinuous T for the same supplied moving T and concludes MovingRecoveryContinuity T hδ. The moving model, forward direction, endpoints, and all-family quantifiers match the reviewed source.

### paperRecoveryContinuity

- Owner: PaperAdapter; kind: theorem.
- Actual type fingerprint: `3279700234`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3726.

The type keeps the original problem and supplied retained T, consuming PaperRetainedIsContinuous for that same value. Its proof handles all nine constructors and returns PaperRecoveryContinuity on T.

### continuousRetainedPaperRecoveryContinuity

- Owner: PaperAdapter; kind: theorem.
- Actual type fingerprint: `3130626708`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3727.

The type concludes PaperRecoveryContinuity for exactly continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem. The proof reads the corresponding existing certificate for that same selected value; it makes no second family selection.

### continuousAt_carriedState_of_phaseNeighbourhood

- Owner: CoherentAdapter; kind: theorem.
- Actual type fingerprint: `1763219235`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3728.

The type consumes continuity of the same original source-equivalence inverse/state on V.laterDomain N and concludes ContinuousAt of carriedState at the same a/G.base_mem. Source inspection confirms the phase neighbourhood is used through open subtype inclusions, with the original F, G, state, and N.

### correctionAt_mem_original_region

- Owner: CoherentAdapter; kind: theorem.
- Actual type fingerprint: `3655378782`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3729.

The type asserts that S.correctionAt i R hR belongs to the original frame tube.region at R. The proof reads that same S.family.correction_spec; it does not choose another zero or replace the original region.

### continuous_nativeMap_of_coherentCorrections

- Owner: CoherentAdapter; kind: theorem.
- Actual type fingerprint: `2582170194`; actual definition-body fingerprint: not applicable.
- Original fresh PUBLIC line: 3730.

The type retains the supplied physical phase slices F, physicalInverse, S, N, hN, and hPhaseNeck. Its local clause C supplies the original HasLocalGaugeNativeC1, phase neighbourhood V, recorded base p₀/equality, and continuity of the same (S.later hN).correctionAt under G's inverse. The conclusion is, for every i, continuity of the original frame.tube.map at precisely those correction states on all Ici N. C contains no native-map continuity conclusion. The proof derives original regional membership, cancels the same sourceEquiv, and uses the original background from C; no new threshold, family, phase, gauge, weight, or endpoint is selected.

## Interpretation and remaining receipt boundary

The generic ray/paper predicates retain their explicit original regional-state and carried-coordinate hypotheses. The coherent adapter consumes the producer's local certificate for the already supplied S and N, then proves native-map continuity; it does not assert an unconditional existence/continuity theorem for arbitrary uncertified states. The named paper-family corollary reads the producer's already selected certified family. These are the reviewed original contracts, with their actual hypotheses visible in the compiled types.

No source modification, Lean build, provider job-log reread, artifact download, ref update, merge, or action-status change was performed by this review. The original checkpoint's full receipt/log/facet joins remain for the separately reviewed hosted consumer and original-archive verification. The successful producer job and this semantic audit cannot be used as evidence for a different final integration without that integration's required validation.
