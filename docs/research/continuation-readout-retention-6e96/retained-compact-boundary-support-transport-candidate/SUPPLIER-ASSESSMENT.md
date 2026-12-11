# Actual suppliers for the original compact boundary transport

## Result and scope

The extra collar `IsSmoothEmbedding` hypotheses of the signed source at [0ba24027](https://github.com/gexahedron/unit-vector-flows-lean/blob/0ba24027864893ec2dd11906f9569fdfc8f1137b/docs/research/continuation-readout-retention-6e96/retained-compact-boundary-support-transport-candidate/JainFirst/Pairwise/NativeRetainedCompactBoundarySupportTransport.lean) are already supplied for **all eight compact constructors** of the original `PaperContinuation`. The precise suppliers are the original named branes and their `NondegenerateEnd` certificates, not a property inferred from an arbitrary `FramedSectionAt`.

The ninth constructor, `selectedMoving`, also has genuine smooth embedded branes and now has exact full-record identities on both real collars. Its retained frame family has the **full cylindrical target**, however. The sphere-product recovery, nonzero-state Gram and signed transport owners in this checkpoint do not type-specialize to it. The remaining issue there is an actual same-original-tube cylindrical adapter, not an unproved support-to-tangent implication.

This is a bounded source/API assessment at accepted main `dbff243b168ee8f94f9964bcc8647b0c804b9418`. It changes no Lean source, selected data, production owner or workflow. New research lemmas remain uncompiled, and this note neither supplies a completed cutoff operator nor closes the sliced-inverse action.

## 1. The primitive fixed-embedding construction

[Assembly.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/Assembly.lean) proves `nonempty_negativeCompactFrames` and `nonempty_positiveCompactFrames`. Their conclusions explicitly use

```lean
NegativeCompactFrames
  (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
  (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ coordinates w u
```

and its positive counterpart. Both original `j₀` and `j₁` are bundled smooth embeddings. The collar facts are simply `j₀.isSmoothEmbedding` and `j₁.isSmoothEmbedding`, restricted to the relevant real half-line. No new embedding, family member or weight is chosen.

[Branes.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/Branes.lean) contains the already existing named-record adapters:
`nonempty_negativeCompactFrames_branes` and `nonempty_positiveCompactFrames_branes`. They start with the original records `low` and `high` and their genuine Lagrangian-embedding proofs `hLow`, `hHigh`. They bundle the same embedding functions with `SmoothEmbedding.ofIsSmoothEmbedding`, using `hLow.isSmoothEmbedding` and `hHigh.isSmoothEmbedding`, and prove the **entire embedding-brane records equal the original records**. Their output remains `NegativeCompactFrames (fun _ ↦ low) (fun _ ↦ high) ...` or its positive counterpart. This is an exact presentation change inside the original construction.

For a family already retained, do not call either existence theorem again. The geometric certificates concern the records named in that family's type, and can be applied directly to its original `T`.

## 2. The eight actual compact paper constructors

[ClassGeneric.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/ClassGeneric.lean) defines `NondegenerateEnd` with the original `low`, `high`, manifold/support facts and actual-flow nondegeneracy. In its existing `compactFamilyBreakingFrames` proof the two exact embedding certificates passed to the named-record factories are

```lean
frame.nondegenerate.1
frame.nondegenerate.2.1
```

Their `.isSmoothEmbedding` projections discharge the two signed collar hypotheses. The existing proof invokes the same `K.family`, member `b`, end coordinates, matched strips and weight. This identifies actual geometric suppliers, rather than adding a desired trace conclusion.

[PaperCompact.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/PaperCompact.lean) selects the following `frame : NondegenerateEnd` argument. [ClassEnds.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/ClassEnds.lean) fixes each record literally:

| Original constructor | Existing supplier passed as `frame` | Original lower / upper records |
| --- | --- | --- |
| `ordinary` | `stageNondegenerateEnd G φ Pm s rfl` | `graphBranes G φ vertex` / `nativeStageBrane s` |
| `compactPhysical` | `cylNondegenerateEnd ... (Physical i) i (paperEnd hQ i)` | Original vertex brane / `nativeTraceEndStageBrane hR small edge i` |
| `compactFinal` | `finalNondegenerateEnd ... (Physical i) i (paperEnd hQ i)` | `chordFinalLowerBrane (Physical i)` of the original vertex record / the same trace-end record |
| `ordinaryToIncoming` | `cylNondegenerateEnd ... (Physical (s,false)) (s,false) ...` | Original vertex record / original incoming trace-end record |
| `incomingToOrdinary` | The same physical incoming `cylNondegenerateEnd` | The same two original records |
| `selectedCompact` | `cylNondegenerateEnd ... (Q.data pminus i) i (hQ pminus i).2.2.2.2.2.1` | Original vertex record / original trace-end record at `i` |
| `ordinaryToSelectedIncoming` | `cylNondegenerateEnd ... (Q.data p (s,false)) (s,false) ...` | Original vertex record / original incoming trace-end record |
| `selectedIncomingToOrdinary` | The same selected incoming `cylNondegenerateEnd` | The same two original records |

These records are constant tracks **in these eight constructors' actual definitions**. That observation is not a replacement of a moving track. The final case uses the genuinely moved lower record, not the unmoved vertex record. The word “cyl” in the compact end-coordinate/certificate names does not change the compact target: these eight branches act on the original dart sphere product.

[Frames/Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean) confirms the constructor connection. `RetainedPaperFrames` has eight `RetainedCompactBreakingFrames` branches with exactly the records in the table, and `retainedPaperFrames` retains the original negative/positive families. Consequently the same embedding certificates apply to **every already retained admissible `T` of those types**, including a subsequently supplied neck-continuous retained family; no equality of independent choices is needed.

What remains for a concrete compact consumer is the existing same-data composition: take that original `T.negative` or `T.positive`, the same endpoint `u`, and the retained endpoint `C/g` with its literal physical-map and range readbacks. Feed those unchanged inputs, the original exact collar and original rate supplier to the signed theorem. This note does not assert that an arbitrary weak regularity existential already exposes `g`, nor does it unpack and reselect a replacement endpoint packet. The earlier retained-packet construction and its exact readbacks must remain attached once.

## 3. The selected moving constructor: geometric facts available

[Frames/Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean) makes `selectedMoving` a `RetainedMovingBreakingFrames` branch, with

- the same `retainedData hQ W p s bCyl` at both ends;
- the same `WB := NativeCylindricalAdmissible.bufferedWindow W`;
- the original `regularityMovingLowerBrane` and `regularityMovingUpperBrane`;
- the original `Kf.family.data c`, direction `forward`, end coordinates and weight.

[MovingPaper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Unconditional/ContinuationBreakingFrames/MovingPaper.lean) proves `paperAdmissibleFrames_moving` by the actual `nonempty_negativeMovingFrames` / `nonempty_positiveMovingFrames` constructors. It uses the original lower embedding from `originalHeightData ... (∅, false)`, the original upper completed-trace embedding, the actual gauge-image identities, and `retainedData_hamiltonian_zero` for this specific cylindrical datum. No general compact Hamiltonian is set to zero.

The new [fa120 collar owner](https://github.com/gexahedron/unit-vector-flows-lean/blob/fa120120ef22519787d7c5334a30a37b3df99722/docs/research/continuation-readout-retention-6e96/selected-moving-collar-branes-candidate/JainFirst/Pairwise/NativeSelectedMovingCollarBranes.lean) proves the full lower records agree as follows:

| Direction | Real negative collar `s ≤ 0` | Real positive collar `1 ≤ s` |
| --- | --- | --- |
| `forward = true` | Original outgoing `lowerBrane` | Original incoming `lowerBrane` |
| `forward = false` | Original incoming `lowerBrane` | Original outgoing `lowerBrane` |

The exact APIs are `movingLowerBrane_nonpos_eq` and `movingLowerBrane_one_le_eq`. They retain the actual profile, height, window and full records. The existing `NativeSelectedMovingEndpointBranes.movingUpperBrane_eq` identifies the actual upper record for every compactified source position.

The smooth-embedding certificates are already concrete:

- `CylindricalGraphBraneAttachment.lowerEmbedding G φ edge P hprofile` is a bundled smooth embedding of the full planar graph times the original moved vertex carrier; use its `.isSmoothEmbedding`.
- `CylindricalGraphBraneAttachment.upperEmbedding edge hR s` is a bundled smooth embedding of the original completed trace times the untouched stage carrier; use its `.isSmoothEmbedding`.
- The actual `lowerBrane.embedding` and `upperBrane.embedding` definitions are those same bundled maps. The collar record equalities transport these certificates to the original moving records without changing them elsewhere.

[CylindricalGraphBraneAttachment.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/dbff243b168ee8f94f9964bcc8647b0c804b9418/JainFirst/Pairwise/CylindricalGraphBraneAttachment.lean) explicitly does not assert the compact-support clause of `BraneData.Valid` for these noncompact branes. Only smooth embeddedness is needed by the new intrinsic tangent lemma, so that compactness clause must not be introduced as a surrogate assumption.

The intrinsic theorem [9ec297](https://github.com/gexahedron/unit-vector-flows-lean/blob/9ec2978010178fd48c1a746b2d4b3acccbb3f364/docs/research/continuation-readout-retention-6e96/intrinsic-brane-support-tangent-candidate/JainFirst/NativeInterface/V2/BraneSupportTangent.lean) is target-generic and already handles these embedding models, including corners. Its proof uses actual local factorization through a smooth embedding, differentiates the resulting germ and respects the literal tangent-fibre casts. Thus there is no remaining arbitrary-support-to-tangent inference at this boundary.

## 4. The precise moving adapter still missing from this checkpoint

The full selected moving target is

```text
CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
  = (ℂ × (UnitSphere × UnitSphere)) × (RemainingDart edge → UnitSphere).
```

`MovingPaper` uses the corresponding full model and `cobordismFixedBoundary_fullAmbientInclusion`. Its model fibre contains the planar complex factor and both selected sphere factors, as well as the untouched spheres. Its retained objects are `NegativeMovingFrames` / `PositiveMovingFrames`.

By contrast, `0ba240`, the corrected `9e03` nonzero-state Gram law and the `6eb215` strong signed recovery interface are specialized to `D → UnitSphere`, the sphere-product inclusion, `FixedSphereProductReadoutGeometry C`, and `NegativeCompactFrames` / `PositiveCompactFrames`. No type equality or regrouping removes the noncompact planar factor.

A faithful next moving application therefore needs a full-target version of the following same-data chain:

1. Keep the actual original cylindrical endpoint readout/tube and its original radius, derivative planes and full branes; obtain the corresponding retained finite-feature native recovery certificates for that tube.
2. Match the actual endpoint and preglue ambient difference through the full inclusion, with the original positive/negative shift and weight. Obtain closed-half-strip native readback and the recovered endpoint-plane membership for the same chosen recovery.
3. Identify the actual full-target Gram maps with both native frame changes at that recovered nonzero state, then apply the already generic intrinsic tangent theorem and the now-proved original collar record identities.
4. Package the resulting maps for the existing original moving retained family. Subsequent bounded first jets, completed cutoff maps, fixed paper phase and uniform inverse assembly remain distinct obligations.

This is an exact interface gap in the present sources, not a claim that production lacks every generic ingredient. The examined production moving constructor already supplies the original frame family, full branes, ambient first-jet bounds and exact collars. This note does not substitute the separately available cylindrical directional inverse for the missing same-tube recovery/Gram attachment, and it does not assert a target trace, smallness or inverse premise as a discharge.

## 5. Consequence for the next application/validation step

The smallest next application of `0ba240` is one original compact matched endpoint using the original named records in the table. No extra smooth-embedding hypothesis needs to be added to a paper theorem for those eight branches: the certificates can be derived from the existing `NondegenerateEnd` suppliers. Keep `T`, the one retained endpoint packet, original `Q`, family/member, complete chords, `δ`, radii and prescribed transport fixed.

The selected moving branch needs the separate full cylindrical same-tube chain above. The current proof of collar support transport neither closes that branch nor closes the full action. No additional source owner, controller or compilation was created for this assessment.

## Source binding and review limits

All production pins below are at `dbff243b168ee8f94f9964bcc8647b0c804b9418`. Full retrieved bytes were hashed; the relevant complete definitions/proofs cited above were read. For the long `Frames/Paper` and `ClassGeneric` owners, this assessment reads the complete relevant structures, branch definitions and caller proofs, not every unrelated command.

| Source path | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Assembly.lean` | 54697 | `fa5dbcd6e1a93374f5f7664812c373a58fa21cab3411d5c410490e56580496e5` | `37a47cf84ae19f056ea10f42585a3921ef0038a6` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Branes.lean` | 15749 | `46170878896131002ade1510779b98c1853d96c5234257b67f8acf95fa77126a` | `09a191dfa31dd13361e5a61e36b2f206787373eb` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/ClassGeneric.lean` | 23137 | `d427279b65cba5139f5262541d382adf62bd2f492a47ac21beac261c0c50c3a6` | `04be90b77303a1d09195346145e7eab75edff400` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/ClassEnds.lean` | 9951 | `793bb1bbe031a01bfa368ffd07dd4e3474eacfea8cfa247aebdacec24de85c30` | `09383747172b52f8dc238459c06002557adc206b` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/PaperCompact.lean` | 16220 | `5ec530c0b33c129a4cf821c0385c85b5ebc06534812174dd3dc7635ec474be4c` | `355f95bb405a698bfb205a998f9a8003189377c3` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean` | 58290 | `3e6b137d1954fb301e3a1480b8c6a5383a56b214023326625dae8136c8314dbd` | `5b2d9d525e23d3d859a6edb6670f1976721ee3f6` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/MovingPaper.lean` | 21136 | `96b6edbe69751bb4cf8d26b81f76bede1ad1736fdebe2059ffb6959c4f3283b4` | `1732a1d539703d27365a8b0277b035cd8e8eb96f` |
| `JainFirst/Unconditional/ContinuationBreakingPreglue/Paper.lean` | 11120 | `6f28087131360cdbca13dc7c812802888a96f079e878895fd7adcca79e0d70e4` | `d76a235abd6b2934581eea0775e779472922d6f4` |
| `JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean` | 9307 | `ea41dbd118f49144389421bf086fd2a7de0f87168e071e2b0fcfaaf15bfa15db` | `437a71684247b54cfaacb09e9cc534dbdb2c4a0a` |
| `JainFirst/Pairwise/CylindricalGraphBraneAttachment.lean` | 11998 | `2ae18fe3812c799d2a5f452ce77ea88f4bb7ce94411aed044ec8810bfd9adb19` | `a6d1b527c28d8c28bd380dcc5034a18d8f8de9ec` |
| `JainFirst/Pairwise/CylindricalGraphBraneAttachmentLower.lean` | 6717 | `a4c10f30d1dd39d4da50ba3c6a45d4eb839f03f7169bb0b53f8e91574d8bc093` | `5d1899848b452b7ce8f1dce9a9cb065f65f98a20` |
| `JainFirst/Pairwise/CylindricalGraphBraneAttachmentUpper.lean` | 4118 | `3925efe10ebe6bdf91f850e160f8d3f2b176ef674a8f45c6c8e1a8b76165489e` | `e0fee6510436b236e562320feda6a0fe816ef532` |
| `JainFirst/Pairwise/NativeSelectedMovingEndpointBranes.lean` | 6100 | `ff23ea70fdd936e267cc86ce657ee461c34372c044ae04f3ad6b60dd83c015e4` | `3639e71e84a64c48ea34af661bc360a5cc09cec5` |
| `JainFirst/Pairwise/NativeSelectedContinuationSectionSelectedTangents.lean` | 4694 | `20e708d3576e100d3aa67752e052149ef3f9758c83730ae09c1c0793f96ba43c` | `5f7e82f709db1788158609d41e96d10b21655dcb` |
| `JainFirst/NativeInterface/V2/Data.lean` | 3066 | `3c18f7601d9a994607d2cec7db4dd2cc8b338a4b9569d99d261f78baa97e9df4` | `892debbd5d2d239c59f8b0adb28b7dbc04dc31dc` |

Research bindings: signed transport `0ba24027864893ec2dd11906f9569fdfc8f1137b` / `eb2483b7503af00148822952dfbd25d7ed89638a1d84b3d3d0a0678070e99a23`; intrinsic tangent `9ec2978010178fd48c1a746b2d4b3acccbb3f364` / `390a0951f30f279ef5c9539d240c371d1106fbef9f02095c9ab478d7984fc91a`; moving collar `fa120120ef22519787d7c5334a30a37b3df99722` / `46d320869a72fa018e0b66e7006e059778d40cf4b47c314fb8af1889aaa5ec90`; corrected pointwise Gram `9e03d110c979dfa9535eefd40d9b8c1e9134cd01` / `62fabd4479ab0d2e239a7f7983b930a5569a2c81962300e69436b41e50e0ae88`.

Independent source reviews received: intrinsic tangent `97f2e792776814284a12fb016536a6e028613f00`, moving collar `da6bd6441fe05e1c652c5370a927f63ad39815f6`, corrected Gram `b12c781d5f5ad647248cc50dcb36606581b09678`. The signed source is awaiting its independent review. None of these source reviews is a compiler receipt. No native execution, raw original payload, archive, index, generated-origin inventory, production edit or validation trigger is involved in this note.
