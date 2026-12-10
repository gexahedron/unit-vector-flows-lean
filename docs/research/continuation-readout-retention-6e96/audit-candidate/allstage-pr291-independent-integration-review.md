# Independent integration review: all-stage original ordinary directional package, PR 291

## Decision and exact reviewed objects

PASS for the exact additive integration head below against the explicitly inspected current main. This is a source compatibility, peer preservation, selected evidence, and integration-scope decision. It carries forward the separate completed fresh contract acceptance; it does not assert a new compiler execution on the integration or a default-CI pass.

| Role | Exact object |
| --- | --- |
| PR | https://github.com/gexahedron/unit-vector-flows-lean/pull/291 |
| Integration head | b68e699257576be0f02e6363f851d41a2e91ec40 |
| Integration tree | 987bee26618340da904d1748327f51c6f5320852 |
| Sole integration parent / original review base | 916e927b6bdb9dde0f3dc155eb1594edf171711c |
| Parent root tree | d1b2ba1544b7aa644017a0f2ac197c87ddaac8c3 |
| Independently refreshed current main | 7bd8abac044f4008f488a1380500a4e2936aa608 |
| Current main root tree | 3ac440f0e876c81bb994cebb02b07a91b7e753a5 |
| Accepted original source | 4265446807fdc38b8e8f70adb64098d2630de15a |
| Original hosted run / attempt / job | 48661828341 / 1 / 149564463375 |
| Original producer | a147c390469ae4f959f3b240d853a8700721d0e0 |
| Exact accepted selected subtree | f43ac501640c940d74aa9b0d8842cdd3bba299af |
| Expected additive merge tree on current 7bd8 | 2fa276dd3f5afab081559a96cdd6e2d078ae1255 |

The original acceptance report is [3a3bae806ff8ac905d87394893859beec0961fdd](https://github.com/gexahedron/unit-vector-flows-lean/blob/3a3bae806ff8ac905d87394893859beec0961fdd/docs/research/continuation-readout-retention-6e96/audit-candidate/original-ordinary-allstages-fresh-acceptance-review.md): 34,752 bytes, SHA256 8eb7f0ff3411460b7c5f95fe1410e98bfc8767f468e5cd5c22de6642e92f0591, Git blob c633d2550ca1b632d5b2d520982e88aad2fe768c. The copy in PR 291 is byte-identical to my saved original report.

## Complete tree and path verification

I independently fetched the immutable integration commit, its parent and tree, the refreshed current main commit and root, and both compare results. The parent-to-integration compare reports exactly 22 additions. The parent-to-current-main compare reports 273 paths, below the 300-file cap. I did not rely on either compare alone.

A second check recursively compared complete non-truncated Git tree objects, descending only where a subtree identity changed. Every fetched tree was re-encoded using Git's mode/name/NUL/raw-object-ID representation and independently SHA1-checked against its declared tree OID. The integration comparison required 14 changed or newly added subtree pairs and independently enumerated exactly the same 22 leaves, all new regular files with exact matching OIDs. No existing file, mode, or subtree member was removed or modified by the integration.

The separate current-main comparison required 11 subtree pairs and independently enumerated exactly the same 273 changed paths: 255 additions and 18 modifications. Its 25 production Lean changes are all additions under JainFirst/Unconditional/ContinuationLevelClass/. The 18 modifications are confined to existing blueprint/evidence/continuation-class-b88d/drafts/*.uncompiled.lean.txt evidence files. There is no modified or removed pre-existing project Lean source, no umbrella modification, and no changed relevant compiler/control file. All 273 intervening paths are disjoint from all 22 integration paths.

The current main commit is a merge with parents 916e927b6bdb9dde0f3dc155eb1594edf171711c and 883ee2d9645f05a954ee7e324920b3d3a3519a1c. Its entire docs subtree is still a2ecaadfab534c54be31be1cff4d80e8a69f50f4, so the newly added accepted-run and integration-doc paths cannot overwrite intervening docs. All prior branch paths are retained by a normal additive merge.

As a further independent check, I applied only those 22 additions to the parent's tree in memory and reproduced the published integration tree 987bee26618340da904d1748327f51c6f5320852 exactly. Applying the same additions to the refreshed current-main tree gives 2fa276dd3f5afab081559a96cdd6e2d078ae1255. This calculation wrote no Git tree, branch, source, or PR. The value is an exact post-merge comparison target if main remains 7bd8 and the reviewed head remains b68e.

## Accepted source and full inherited closure

The two production additions are exactly the accepted implementation (62a5c651...) and exhaustive-origin audit (65340f7a...). The contribution manifest is the exact accepted singular-action manifest, SHA256 0d9290db5aa8f9fed8d523054f13d364bfaeff379d5d9349c4f873f839beda1c. It lists precisely the implementation and audit roots. No historical uncompiled variant, alternate audit, or extra Lean owner is promoted.

Before the workspace disconnected, I independently reran the complete original import traversal and source-Merkle reconstruction on parent 916. This was a separate check of the root's derived closure, not an assumption from root-count equality. The full current project map contained 11,135 leaves and reconstructed the exact public JainFirst tree 6d8af793d64003736cbcf99249ec2a76c418d405. The root JainFirst.lean blob was d9698a334082fdb1a8f05445b4f116aae9bb6c95.

The original accepted source closure contains 3,186 project modules: two owned roots plus 3,184 inherited modules. Every inherited original source Git blob equals the corresponding current-parent blob; only the two new roots are absent. The traversal also records 1,094 external import names. The canonical complete graph SHA256 is f1dc2080b22a851eedce816cf2e65fb3ebe8c97bb08c57385fc0c0f3f3d2e9cd. My independently reconstructed graph matched the root graph entry-for-entry.

The native independent review is under /tmp/jain-6e96-allstage-integration-independent-review/, including check_current_closure.py, independent-current-source-closure.json, public-current-input.json, and current916-project-blob-map.json. The separately inspected root report is /tmp/jain-6e96-allstage-main916-integration/source-closure-review.json, 1,769,102 bytes, SHA256 c8e1cbdf16326bea8b607d706476c3f9d7224e2f41b0f86a08431668aa59accf. These large derived maps are not included in this publication.

The complete current-main tree comparison extends this result to 7bd8: it preserves every inherited project source and the same umbrella, adding only 25 new project modules. Consequently the current project map has 11,160 prior-and-new leaves, its public JainFirst tree is cee6a25d166735d9a8842d8585da138831097240, and the unchanged original import graph still reaches exactly the same 3,184 inherited blobs. Newly added, unimported files do not alter that graph. This extension does not assume that all new peer source is outside the repository; it proves that every actual imported source is unchanged.

## Exact relevant controls and peer preservation

All six complete public parent-916 controls had been independently fetched and compared byte-for-byte with the accepted original controls. Current 7bd8 preserves the toolchain/package root blobs and the entire parent tools subtree f3e88aafbbaaddc5777006a6dc7a95f5498fe256, so these six identities remain exact:

| Path | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| lean-toolchain | 25 | 582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a | 00f848359b1cdaf7c12cd6b7acc5b4364752e154 |
| lakefile.toml | 342 | 112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d | 8ca984471b85e5b56644f7aa12d55f988beb7f58 |
| lake-manifest.json | 3474 | 540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10 | 91cb985e775b02a98ea5f72c4c696893702c6e03 |
| tools/lean/ci.py | 29604 | 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be | e54aab6a61d786c96d0ea94301f92240e4296ae5 |
| tools/lean/local_ci.py | 2577 | 860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28 | 528600442d775a845dffb9cb97cd7526f4c868c1 |
| tools/lean/lean_gate.py | 1401 | 83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e | 6ca3bf0ddf9629f721a4c1c494534d33da641d4b |

This is equality of the relevant six-file compiler/package/driver control set to the accepted source. It is not a claim that the whole current tools subtree equals the accepted source's historical tools subtree: unrelated peer tools had previously changed and are preserved.

The current .github subtree is the same as parent 916, OID 5aab3735e66927fe9b52b15157913f42243f1f06, and PR 291 leaves it unchanged. The default workflow remains Git blob 9e81e5fcfde86b1f6cfe5fe24a2a33f241cc1e3d. AGENTS.md remains a8036760936e5fe6947bde3efeb742a02bde4b90. Current README.md, paper, archive, tools, existing source, and all peer blueprint evidence updates are outside the PR delta and preserved.

The published SOURCE-COMPATIBILITY.json accurately names the original parent 916 as its historical integration base. This independent report explicitly supplies the later 7bd8 extension; it does not relabel the original hosted run as a build on either main commit.

## Selected evidence: complete public readback and bounded reconstruction

I fetched the complete text of every one of the 22 public leaf blobs, independently UTF-8 encoded it, recomputed its byte length, SHA256 and Git blob SHA1, and checked all expected identities. The hash implementation was checked against standard SHA1/SHA256 known vectors and the pre-existing accepted source/report identities; tree reconstruction was also checked against the known published head.

The accepted-run subtree contains exactly 17 files totaling 146,193 bytes. PUBLICATION.json has SHA256 1a20db5412e6e59263e4cb11c91acb13bb02ecd5b698d6bf6fd08f4387226518 and enumerates all 16 other files exactly. Every declared size/hash/OID/path matches the complete public readback. There are no extra hidden files in the subtree.

The literal manifest selects exactly five original records totaling 57,837 bytes. I independently concatenated their literal parts in JavaScript, checked the per-part SHA256/Git OID/size, checked each reconstructed record, and matched every result to the original accepted packet identities. This offline-host check is not described as a new Python invocation. The unchanged 2,142-byte reconstruction helper has SHA256 2527550e792f6082b7df58649be5b08c153b70022297f592f7e9bf63083e3191; it has also been independently executed read-only by compile_monitor, whose 2,400-byte subset review is SHA256 a62e03bfa4674849c58cc504e81e99eef48b52d370ae70345ab5a75bf757e4a4.

The five originals are plan.json, summary.json, strict-results.json, fresh-driver.log, and the complete module audit. The exact public verifier 76197c6... and parser 050c37... are unchanged. The original review-required summary and acceptance none remain unmodified. The separate full mathematical review supplies the acceptance judgment.

Both original unchanged verifier executions were already completed by compile_monitor and evidence_review against the complete original packet. Their outputs are byte-identical: 23,439 bytes, SHA256 2b7a61def7cbd4d662e346a9106492aa7e5a350003909359c812cb690afa6493. The derived summary accurately records two fresh roots, 15 copied original files, 41,392 inherited mappings, 70 distinct import receipts, and the actual exhaustive audit totals: one owner, seven actual declarations, seven exported, zero private, six required public theorems, seven stored bodies checked, no public-definition/structure/private contract requirements, and only propext/Classical.choice/Quot.sound.

The selected packet contains no ZIP, base64/archive encoding, complete inherited inventory, full job log, or full verifier stdout. The omitted original index, inherited-record and stdout identities occur only as bounded provenance/count/hash fields. The README clearly states that the full verifier needs the original complete Actions artifact, and that this selected reconstruction helper validates only the five included original records. The earlier automatic rejection of complete directional archive export is described accurately as the historical reason for this narrower publication policy; no prohibited payload is rerouted here.

Historical pre-execution checker binding records are copied unchanged, with executed/acceptance false where originally recorded. The README distinguishes that history from the subsequent actual successful run and independent contract acceptance. I found no stale pre-execution record presented as the final acceptance decision.

## Mathematical and action scope

The full actual acceptance review read all six rendered public theorem contracts and the seventh generated Fact theorem, their actual origins, all stored bodies and permitted axioms. This integration preserves that exact source and review. Its six public heads are:

1. exists_certifiedBaseOrdinary_referenceSection.
2. isFredholm_originalOrdinary_directional_empty.
3. exists_originalOrdinary_directional_rightInverse_empty.
4. isFredholm_originalOrdinary_directional_allStages.
5. exists_originalOrdinary_directional_rightInverse_allStages.
6. originalOrdinary_empty_directional_ker_finrank_le_one.

The all-stage statements retain the original StageWeight and an initial BaseModelWeightCap with the inequality for the same original weight. The right-inverse statements retain the explicit original weighted-linearization surjectivity. A certificate is constructed for an auxiliary reference chart and transferred to the universally quantified original chart through the actual variable frame comparison; no certificate is retrofitted onto an arbitrary prior choice. The original C, its geometric weight, planes and Hamiltonian data are retained.

The empty-stage kernel theorem retains the original local packet, nonstationarity, and local moduli isolation, and asserts dimension at most one. Neither this theorem nor the integration supplies a nonzero kernel generator, uniform assembled inverse, phase normalization, or the final original sliced inverse. The integration README states these limits correctly.

Current blueprint/frozen.json remains Git blob 80cbafc38ab9c980c2ef0c289c05efc8bf0f17fe; blueprint/milestones.json remains d795bc20bf270991a9cda88c418995df14dd57e3. Their previously reviewed continuation-maps--breaking-sliced-inverse action remains active and Open, with the same original selected-data and breaking-family obligations. The intervening main changes modify evidence drafts only, not these contract/status files. PR 291 changes neither them nor paper files. No peer obligation reduction or action closure is attributed to this package.

## Exact 22-file inventory

Abbreviations in this table: accepted-run/ expands to docs/validation/continuation-original-ordinary-allstages-6e96/accepted-run-48661828341-attempt1/; main-integration/ expands to docs/validation/continuation-original-ordinary-allstages-6e96/main-integration/.

| Added path | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| JainFirst/Pairwise/NativeOrdinaryOriginalDirectionalAllStages.lean | 14698 | 62a5c651b85dc4d87912eaed4f1f91c8b3a0127b4a04479a8b2cbeb5683df89b | 065c526556b61ead152ae47aa97b4b7ede430e72 |
| JainFirst/Pairwise/NativeOrdinaryOriginalDirectionalAllStagesAudit.lean | 22987 | 65340f7a17d079cdd670428dff7cab61a48963dd43f8d9a3a4b56dfada1d0fa4 | cd6d13660f1f68e2ea28442a1becd2177484bab0 |
| ci/lean/contributions/continuation-original-ordinary-allstages-20261210-6e96.json | 239 | 0d9290db5aa8f9fed8d523054f13d364bfaeff379d5d9349c4f873f839beda1c | 938db73a8cc60b9a92ddae7b83cfcc7e5c1c3253 |
| accepted-run/PUBLICATION.json | 4112 | 1a20db5412e6e59263e4cb11c91acb13bb02ecd5b698d6bf6fd08f4387226518 | 8115e98ca9a0bf406451df5def70b2ccc93fd849 |
| accepted-run/README.md | 3991 | 2a60b42fcc09d169d7594e75c608a88a70502b21c8ef5adf5f2db71fe071b8e1 | 1cc451f16ebcb12a8b3218abe9756817f2448824 |
| accepted-run/independent-contract-review.md | 34752 | 8eb7f0ff3411460b7c5f95fe1410e98bfc8767f468e5cd5c22de6642e92f0591 | c633d2550ca1b632d5b2d520982e88aad2fe768c |
| accepted-run/independent-review-executions.json | 707 | 0ed067ef87213a6a4562a4838b4893a8327c5642951b668d9f35d888ea2a0d48 | 16d3fd475fc271fb862d8745510379dbfe42d31b |
| accepted-run/originals.manifest.json | 3148 | aaf0e2d1ef8ff5de52046eb4aa644c8e54b4c658e7dff584422b5605c13090a6 | dd0b1e1bef85ae62db1cd9aa3bc6f78b8f33836e |
| accepted-run/originals/run/logs/JainFirst.Pairwise.NativeOrdinaryOriginalDirectionalAllStagesAudit.log | 14011 | 16c32d2f46d1553265eec629437c41c1266765a45771368aea6ac218e0b4d2f0 | 18be4311f4b07f6c74f4390af085eac3c7340941 |
| accepted-run/originals/run/logs/fresh-driver.log | 15316 | 24899246ffdd3137cdd3815a5b14769e7103a60b6454268838a6b6aafbf6e07e | 139408b0d0a7af875940e91313d9008fe9ed764a |
| accepted-run/originals/run/plan.json | 1700 | 1b7234ebd7760dada3d6d7e9d4335d886dce7bcfbe31cc0cb418d07ecbb4da94 | 437fec4f43931ca107d78ac051637486a805313b |
| accepted-run/originals/run/strict-results.json | 24067 | ccba6fa686146286f06500f23e3efdb1bc27036d037eed01014acb08af3175e3 | 72a24866f3dd75491928eb2ac6ac69d0240f4af2 |
| accepted-run/originals/run/summary.json | 2743 | 9cbd673afdaa7d9b33f6cb501f4be9ca3b1adc35cebb04822857777742b0566e | d7d5b5e673ed1a605a95009a3ad8c027b4df599e |
| accepted-run/provenance.json | 2829 | abb9a7091a43fccf0f5a31d500ed2fdcf47a485bf27a328d5e4f546023736d2a | ccd26c79627eb18837a7bd2153a1ce867e618156 |
| accepted-run/readable-wrapper-binding.json | 787 | 543b062b74ea91e3b1f9b2cbbba368a1d3e296fdc4fbb6aa59a41c0067694953 | 6789d45a169326b86d4b1e4595b1b4210ed4fe80 |
| accepted-run/reconstruct-original-text.py | 2142 | 2527550e792f6082b7df58649be5b08c153b70022297f592f7e9bf63083e3191 | 2f052c9196b64f2459275573ff5ccbb5b17bc9b6 |
| accepted-run/root-readable-wrapper-review.json | 446 | 5fdb47a282fe43e46fe39aab992f2d56624dcde77aee645690902f8527eb66d0 | 3dcce093869e3be22d81e262f9b80d059090a414 |
| accepted-run/verification-summary.json | 4173 | b1b672c7b0323787f164a225a0658b9f5035e4c67ac57f187a1311d343096883 | 77d3a17f3b996ae91205ecf5c7abfbbe887d7a51 |
| accepted-run/verify-hosted-original-ordinary-allstages-readable-42654468-48661828341.py | 15249 | 76197c6fe38530ae21c6952a6acd3bc17ddfbdd04e0005d07fdb00048410655d | d4ebd7eb7b6914c7a0a5e05fdbd5b8f4bd1366c2 |
| accepted-run/verify_original_ordinary_allstages_audit_records.py | 16020 | 050c37ebe6e348d0432b90638e7a40fe82def51a912b8d76f14a33f73699c59e | a757458659b47953d301659ef785a84c1337f0dc |
| main-integration/README.md | 4695 | d85e7cd072e21f91ce393e0965e327b94466795eab3079d694422fc16685e646 | 7c8946e7a8a2a42846799e00a080b7a4bbc8b31e |
| main-integration/SOURCE-COMPATIBILITY.json | 3601 | cf7b8d927035bef69307ae268338e992b3886e4279535e3eeef1ab0ec188c4ba | 105b4f094ccbdcb9f57a6f60b155bf0e4dda9718 |

## Review limits and handoff

This report approves the exact head and the explicit current-main snapshot above for a peer-preserving normal merge. Root retains merge ownership and must check the current base/head before merging; a further main move is not silently included. The expected merge tree is a deterministic in-memory construction, not an assertion that a merge has already occurred.

No source/controller/compiler/cache mutation, new Lean execution, hosted binary download/replay, or default-CI acceptance was performed or inferred by this integration review. Original fresh acceptance belongs to source 42654468 and run 48661828341/1. The independent tree and source-closure evidence establish compatibility for this additive integration.

Reviewer: evidence_review. Date: 2026-12-10. Report published as one isolated docs addition; the production PR is unchanged.
