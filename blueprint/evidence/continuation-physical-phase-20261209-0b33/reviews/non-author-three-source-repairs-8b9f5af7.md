# Independent non-author review: three observed-error repairs at 8b9f5af7

Date: 2026-12-09 UTC  
Reviewer: final_contract_review, independent of all implementation authors  
Decision: **GO at source level, limited to the exact three-file repair below.** Fresh elaboration and full runtime, transcript, artifact and original-contract acceptance remain pending.

## Exact scope and source preservation

The reviewed candidate is [8b9f5af71de5c655b6aa09dab65beddfa8de5996](https://github.com/gexahedron/unit-vector-flows-lean/commit/8b9f5af71de5c655b6aa09dab65beddfa8de5996), tree `aa4f95d059dee70f6269b4bc0572969583efab4f`. Its ordered parents are:

1. `ca24430826f47afc9ecadeaa4a3ffdb746a94726`;
2. compact author helper `8563984fd7571d74a2e37d5c100655d7b0edfdc0`;
3. moving author helper `9c8a559959edeba2189c61c140068ba6c89013a8`;
4. physical author helper `05df9bf4a6a2f7c904a83fc9f0db5bd93a5cbfa8`.

I independently fetched the Git commit, all three complete blobs and the changed Git subtrees. Comparison with the first parent found exactly these three replacements, all retaining mode 100644:

| Source in ContinuationPhysicalPhase | Previous blob | Candidate blob | Candidate SHA256 |
| --- | --- | --- | --- |
| CompactReference.lean | `81982dc1ea1d690cc1dfcaa596a3ec81f9f304bd` | `89ca856de32a1f6686d4330fccd8c45e1517bd98` | `fbc820ec910303809fb2435abaeaef9b6bcd295dfcef8ff7427ee4c048eeccb6` |
| MovingReference.lean | `500fcf8f549c0546c43d63679bef52af2504cb17` | `327bd94f33f9b15c40be157918aaac6bfc3f668e` | `f13bd518e05ddd88a3b9bff442b1a7f39c5ade89bafd0131e03202107d1c4fde` |
| PhysicalPullback.lean | `04b8e6ba086fb9112604ba0b83ab7d78e3268612` | `0b3a975815ce1f6f50c06df608ef40eee4ca76d8` | `aa9cf176bc4e421dadf8bcc6d40430608d83f12416a2ce6ab94f7660b0a4c369` |

The first parent's tree differs from reviewed primary `885cf03c6183a023dc98319464acd1c5c72115b5` only under blueprint. Every other path and mode is preserved in this candidate, including the other 30 implementation owners, audits, manifests, common gates, workflows, configuration, original dependencies and manuscript. The six previously identified preventive namespace edits remain absent. No new public declaration or audit-count change is introduced.

## Actual diagnostic basis

I read the complete saved [job log for run 48368258003, job 148533063726](https://github.com/gexahedron/unit-vector-flows-lean/blob/05df9bf4a6a2f7c904a83fc9f0db5bd93a5cbfa8/blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-integration-48368258003/job.log), blob `71c51a8169b4f888dca8667c5a2ecd5368e98fc9`, and recomputed its SHA256 as `86c4072e82664e5f24d42ed4f9f8ef284fad99fa2b6f443a77de84abe6d2e872`.

That run used integration `c62f1e9cf68904045fee8e9d299220da50dcf70f`, matching the primary885 implementation sources. Its incremental build reported exactly seven source errors in these modules: three negative-shift mismatches in each reference module and one inverse-coercion rewrite mismatch in PhysicalPullback. It also reported the three deprecated set-membership lemma names changed here. The prior namespace, local-model-notation, chart-certificate and open-strip errors no longer appeared. The run did not reach a complete strict fresh audit; the saved pack reports build_status failed, complete_fresh_receipts false and audit_inventory_corroborated false. I have not independently reviewed that uploaded archive.

## Compact and moving reference repairs

Both new local equalities identify the complete functions
`(fun z => (z.1 + -R₀, z.2))` and `negativeEndPoint R₀`.
I checked the actual unchanged definition in CompactAlignment, blob `3593bcf67eae7096bf6325a0b75ab03f098d31b1`: `negativeEndPoint R z := (z.1 - R, z.2)`. Function extensionality, product extensionality and the symmetric subtraction-as-addition identity therefore prove exactly the needed equality.

The three subsequent goals rewrite by this function equality and reuse the original `hJone`, `hJsmooth` and `hJcompact`. I checked the actual producer `exists_smooth_normalized_shifted_reference_component_test` in ReferenceComponentTest, blob `d169343c960604bb210a44c99ad09bcb90b1a8a6`: it supplies those certificates for the literal addition shift at parameter `-R₀`.

The same selected test J, cutoff, physical covector, actual component derivative and reference neck are retained. The intrinsic CotangentBundle smoothness statement is unchanged; there is no replacement covector, new tangent norm assumption, weaker support claim or rescaled normalization. Both positive sections are byte-identical to their prior sources.

Deleting the three-line local equality and reversing the three proof-expression replacements reproduces each complete previous file byte-for-byte, including all theorem headers and hypotheses.

## Physical inverse repair

The retained chart source and graph certificates remain explicit through the previously reviewed `include hsource hgraph`. This round adds no parameter or hypothesis.

In `reference_physicalPhase_at_centre`, the existing source membership and graph equality still yield `C.left_inv` at the zero fibre. Instead of asking the rewrite tactic to match the two coercion presentations, the proof applies `congrArg` to the second component, obtaining that the same `C.symm` fibre value is zero. A second `congrArg` applies the original scalar integrand, and linearity at zero closes the equality. This is the original pointwise inverse argument at the original chart; no alternate inverse or integral is chosen.

The other three changes use `Set.mem_ofPred_eq` exactly as suggested by the observed compiler warnings. They leave the open-strip predicates unchanged. Reversing those three names and the single inverse proof replacement reproduces the complete prior file byte-for-byte.

In particular, the four theorem headers, imports, original finite-dimensional model-fibre assumption, literal infinite-dimensional `StripW1p δ planes 4` source, original source region, full radius, same chart, plateau hypothesis, signed shifts and source functional are unchanged. The whole-region pullback proof changes only the deprecated membership name. There is no uniform inverse assertion or finite-dimensional Sobolev assumption.

## Evidence limit

This is an independent bounded source review. I did not edit implementation, manuscript, gates, manifests or workflows, move active refs, run a compiler or mutate a runtime/cache. The candidate must still be elaborated and its actual public types, expanded bodies, origins, recursive axioms, fresh source/output provenance and complete artifact independently reviewed before any full-action acceptance.
