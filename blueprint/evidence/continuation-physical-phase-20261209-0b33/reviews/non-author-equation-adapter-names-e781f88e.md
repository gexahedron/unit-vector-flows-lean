# Non-author source review: observed EquationPredecessor name-resolution repair

Evidence date: 9 December 2026 (UTC). Reviewer: `/root/independent_signed_phase_review`.

## Decision and exact producer

**Source GO** for integration helper/producer `e781f88e356706c1aa09a6e30b2601e0ef811de2`, tree `b7c1c42932ac4e74bf2cb0451f228f891ff875f5`, with sole parent `5dbff7f26ee84985845fadc7f1c6ec0365ddccf3` (tree `86c8bef816ee628a85482e15c842b318750c486d`).

The helper itself is the next producer; no second composition is needed. Its only modified file is `JainFirst/Unconditional/ContinuationPhysicalPhase/EquationPredecessor.lean`. The repair adds the existing preglue namespace and qualifies six instance references in the actual failed attribute command. All declaration statements, definition bodies and theorem proofs remain byte-preserved outside those two command edits.

This is source approval for the exact tree, not successful compilation, fresh-receipt acceptance, exhaustive audit acceptance or artifact admission. The next actual build determines the resulting diagnostics.

## Original failed run

I independently fetched the run metadata and complete original decoded log for [run 48420852340](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48420852340), job `148721410441`. The run is completed/failure at exact source `5192625bbbd7b4fbcc697c7ec855724b92cd1542`, tree `ae0dc2876be0a353b03bc6db879ffa5b79b327ab`.

Independent log binding:

| Quantity | Value |
| --- | --- |
| SHA256 | `1dd088352f26ffb1877f8a62d21665e5d92905626114d9b0db455f56f380ccde` |
| UTF-8 bytes | 132,261 |
| JavaScript characters | 132,173 |
| Newline-split entries, including trailing empty entry | 1,074 |

I read the complete owned diagnostic section. Exactly 20 owned Lean errors occur, all in EquationPredecessor:

| Diagnostic | Failed-source positions | Count |
| --- | --- | ---: |
| Unknown ChordFlowCoordinates | 91:43, 92:43, 145:43, 146:43 | 4 |
| Stuck typeclass instance | 100:22, 154:22 | 2 |
| Ambiguous movingAssemblyBaseNormedGroup in attribute command | 131:27 | 1 |
| Unknown dependent compact/moving predecessor lemmas | 218 through 234 | 9 |
| Unknown paperEnd | 298:48, 302:50, 306:57, 310:57 | 4 |

The log explicitly lists the Frames and EquationContinuity interpretations of the ambiguous instance name. The separate final build-failed line is not an additional owned source error. There are no owned Lean warnings or deterministic heartbeat-timeout diagnostics.

The log records `PaperPhaseContract` built incrementally in 136 seconds at 22:48:40 UTC. That event corroborates progress from the preceding namespace repair. It is not a strict fresh receipt, and cumulative incremental progress is not treated as completion of the full implementation/audit gate.

## Exact source delta

I fetched and reread all 342 newline-split entries of the failed adapter. Its full text at the failed producer is identical to its text at the helper's evidence-only parent.

| Binding | Old source | Repaired source |
| --- | --- | --- |
| Git blob | `22858b72b688be4eac7aa305832b1b0740c0ab16` | `9040fdea5cf06ca86a8be505536ec3075dc60b9b` |
| UTF-8 bytes | 17,455 | 17,826 |
| SHA256 | `5fb45b80245fa74b1ee966de1849c4c55d62f6323dee28a96dc8f28c52404a7a` | `e5a19cdb27189ff74e9918d2b2360f3c3de4be3b14df0fb07e016937dbece308` |

The first edit adds exactly one line immediately after the existing Frames open:

```lean
open JainFirst.Unconditional.ContinuationBreakingPreglue
```

The second edit rewrites the failed local-instance command as:

```lean
attribute [local instance]
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedGroup
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureDerivativeNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper
  movingFramesTraceAtlas movingFramesTraceManifold
```

The six references preserve their original order. Removing the six explicit namespace prefixes gives the original attribute token sequence, with only line wrapping different. The final two trace-instance references remain unchanged.

I verified both directions over the complete source: applying those two specified command edits reproduces the repaired text exactly; deleting the added open and restoring the original attribute block recovers every old byte. The commit records eight added lines and three removed lines in this single file. The repaired source has 347 newline-split entries.

No import, public declaration header, definition body, theorem proof, budget or other option changes. In particular, the existing 6,200,000 heartbeat budget, 240,000 instance-search budget and `autoImplicit false` remain intact. The edits introduce no new instance definition or mathematical premise.

## Original declarations behind the repair

### Coordinates and paper endpoints

The original Coordinates file, blob `770c135374c368da3e083e253de6cb78110927c3`, declares `ChordFlowCoordinates` under `JainFirst.Unconditional.ContinuationBreakingPreglue`, as already independently checked in the preceding review.

For this round I directly fetched `ContinuationBreakingPreglue/Paper.lean`, blob `d76a235abd6b2934581eea0775e779472922d6f4`. Its namespace is the same Preglue namespace, and its existing public `paperEnd` theorem returns the endpoint certificate read from the original `hQ` end-family data through `physicalEnd_of_endMembers`. Thus the one namespace opening resolves both observed groups of missing names without selecting a new endpoint or changing the problem data.

I also fetched the original `ContinuationBreakingTraces/Paper.lean`, blob `9f458c75614998c8e76c6aceb1a4a627f52b1c6b`. Its existing compact physical/final/incoming trace branches use the same `paperEnd hQ` certificates at the same indices as the adapter. The repair keeps those actual certificates and all arguments untouched.

### Moving normed structures

I independently fetched both conflicting declaration sources:

| Source | Blob |
| --- | --- |
| ContinuationBreakingFrames/MovingAssembly.lean | `43768ef7571aa1978ee806ee42ba01a61ea32985` |
| ContinuationEquationContinuity/MovingCanonical.lean | `b58516bce57e6ab3b61cfd82b41ae4382b172522` |

Both source namespaces contain all six names in the failed attribute command. Their declarations occur at Frames lines 110, 113, 116, 117, 121 and 125, and EquationContinuity lines 65, 68, 71, 72, 76 and 80. I read the complete instance blocks and their Base/Feature/Jet notation. Those written blocks and notation are text-identical under their respective namespaces.

Qualifying the references to the original Frames declarations selects the existing structures used by the retained frames and primary phase owners. It does not create a replacement norm, model space or properness assumption. All six qualifications are confined to the single failed command whose first ambiguous name the compiler reported. The two trace-instance references are left alone.

This is source evidence for the intended resolution. It is not a claim that the previously failing command had accepted kernel terms or that source-text equality independently proves elaborated instance equality.

## Same-witness and paper-contract semantics

I reread the unchanged adapter and the relevant original equation/native/retained declarations. The exact native C1 predicate is in `ContinuationEquationContinuity/EquationNativeContinuity.lean`, blob `cbbdb5be18a770d2f86701d0a8ab033bbbb36641`. It contains background continuity, offset continuity and one local existential carrying radius, neighborhood, region, smoothness, C1 and native-map continuity.

The adapter's preserved projection is:

```lean
  obtain ⟨ρ, hρ, N, hN, hbase, hregion, _hSmooth, _hC1, hnative⟩ := h.2.2
  refine ⟨ρ, hρ, N, hN, hbase, hregion, ?_⟩
  simpa only [ContinuationEquationContinuity.gaugeNativeMap] using hnative
```

It retains the same supplied gauge and the same existing positive radius, neighborhood, base membership and full region clause. It does not reselect any witness or require the desired phase conclusion.

The original retained declarations are in `ContinuationEquationContinuity/Retained.lean`, blob `74fdbf123e5975453b7855bc33289a45bd100019`. I read the compact and moving predicates, the all-nine-case predicate, the `continuousRetainedPaperFrames` definition and its certificate. The selector is the `.val` of the joint retained-family/readout/continuity subtype; its continuity theorem is the matching `.property`. The adapter continues to apply the phase construction to that literal certified family. It does not assert equality with the older arbitrary retained selector.

The following source semantics are preserved:

- Compact and moving predecessor proofs use the same original negative/positive families and keep each original gauge before projecting C1 to C0.
- Whole-fibre readout naturality remains independent of the base/gauge quantifiers. No `hFeatures` or phase-conclusion hypothesis is introduced.
- All nine paper cases transfer certificates on the supplied retained value without constructing a replacement value.
- The phase output and `equationRetainedPaperBoundaryTraces` use the identical `continuousRetainedPaperFrames` expression, at the same original weight.
- Boundary traces still come from the existing arbitrary-family trace theorems on that supplied family. Their endpoint certificates, branes, embeddings and matched-component data are unchanged.
- Both breaking signs and the moving-direction parameter remain unchanged.
- The fixed physical covector/phase, original radius/full tube region and scalar closed codimension-one slice boundary remain those of the already reviewed phase contract. No Floer operator inverse or uniform neck estimate is added.
- No nearby-coordinate theorem is claimed by the boundary attachment itself, and no new equality with a previously selected family is assumed.

No mismatch with the previously reviewed paper-phase contract is introduced by these name-resolution edits; they require no manuscript change. Successful elaboration and actual printed types/bodies still require the next verified evidence.

## Seven-owner expectations

The original non-author expectation report `non-author-signed-phase-expectations-36152f99.md` remains the full enumeration, blob `bae1b4dd3253e1eb11ea5dc93f2fe94fca7a7790`, SHA256 `be73ed269a1b75914538e57de97d2ed5288979bf834ae818a3958fedc65043fc`.

The bounded scope remains seven owners, 96 heads and 29 required expanded definition bodies. EquationPredecessor retains exactly five theorems and two definitions:

| Kind | Unchanged declaration name within ContinuationPhysicalPhase |
| --- | --- |
| theorem | hasLocalGaugeNativeC1_to_nativeC0 |
| theorem | retainedCompactIsContinuous_phasePredecessor |
| theorem | retainedMovingIsContinuous_phasePredecessor |
| theorem | paperRetainedIsContinuous_phasePredecessor |
| def | equationRetainedPaperPhaseContract |
| theorem | nonempty_equationRetainedPaperPhaseContract |
| def | equationRetainedPaperBoundaryTraces |

All seven written declarations and both definition bodies are unchanged. The other six owned source files are byte-identical to the failed producer. Required-head/body expectations therefore remain applicable, with their actual compiled forms still pending.

## Full tree and control preservation

I compared the helper's complete tree against its sole parent and compared the evidence-only parent against actual failed producer 5192625b. The Merkle traversal used 17 distinct nonrecursive trees across nine changed subtree pairs, reusing eight previously verified immutable tree reads and fetching nine new ones. No result was truncated.

The complete deltas are:

1. **5dbff7f2 → e781f88e:** only EquationPredecessor changes from `22858b72b688be4eac7aa305832b1b0740c0ab16` to `9040fdea5cf06ca86a8be505536ec3075dc60b9b`, retaining file mode 100644.
2. **5192625b → 5dbff7f2:** only the preceding non-author PaperPhaseContract review is added, blob `032a98bca070dae3e0a6ab68ad3c00aa6a0df7c0`. There is no source or control change.

The integration phase directory remains 38 entries. Exact protected bindings include:

| File | Preserved blob |
| --- | --- |
| CompactPhase.lean | `4bc6dcc539e97b1ab5f389447cbb0adc3856c061` |
| MovingPhase.lean | `906948ccfecbd605715368429d021553ab726ae8` |
| CompactNativeContinuity.lean | `f0299f8ed94acfdbaa0316683c8af17be0919c9f` |
| MovingNativeContinuity.lean | `a9254119299e71023191ca38eba84690e2ac2e68` |
| PaperReferences.lean | `73872f7c99db1627ef05c0d9b9586c24a417af87` |
| PaperPhaseContract.lean | `00d1e51b4b3bcd13ef13c659b38b5eb24e459581` |
| CONTRACT.md | `d0d82f00d3e7ab8d5ef5c8dc209876e7912f3baa` |
| Audit.lean | `d55f28b55dc63b84199402ab719f28422d5b1d13` |
| NativeCoreAudit.lean | `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` |
| EquationIntegrationAudit.lean | `38e006f9ea72a210ad29a00774e31a11a457f6d1` |

All peer sources, contribution inventories, workflows/gates, manuscript files, options outside the adapter, and action-status files retain their original tree bindings. No deletion or mode change occurs. This is an integration-only adapter repair; it does not modify the separate primary source candidate `22ae26adfe77c13985f3ca9af270aec517201d19` or add the adapter to that primary contribution.

## Acceptance boundary

The latest independently inspected producer failed. PaperPhaseContract's incremental success and the accumulated incremental progress of other owners are not promoted to fresh or exhaustive acceptance.

No compiler, artifact verifier, archive inspection or cache mutation was performed by this reviewer. No proof source or shared primary/integration/main ref was changed by this reviewer. Only this dated report is saved on the private review branch, with the prior report commit as its sole parent and no integration or peer ancestry imported.

The phase action and prerequisite equation-continuity action remain Open. Actual full fresh receipts, all 265 integration heads and 57 required expanded bodies, declaration origins and allowed-axiom checks remain pending verified runtime evidence. My bounded responsibility remains the seven-owner 96-head/29-body review.
