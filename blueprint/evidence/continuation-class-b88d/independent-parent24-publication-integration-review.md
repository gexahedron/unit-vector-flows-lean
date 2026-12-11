# Independent publication integration review: parent junction batch

Result: PASS for the exact publication candidate `aedaf338534de5d33bc19a3b1934ce02e16a4873`, tree `717f2f205cef44dba4dce988ec8d63387a623596`.

This is an integration and source-binding review. It does not repeat the separate hosted execution or compiled mathematical-contract reviews and does not declare the full level-class-conservation action closed.

## Independent tree comparison

I fetched the candidate commit and independently traversed the complete differing directory trees against main `916e927b6bdb9dde0f3dc155eb1594edf171711c`, tree `d1b2ba1544b7aa644017a0f2ac197c87ddaac8c3`. Identical subtree SHA values were retained as exact recursive equality certificates. All returned tree pages used here were untruncated.

The comparison finds exactly 272 changed blob paths, with no deletions: 25 Lean files (24 implementation origins and their exhaustive audit), one contribution manifest, and 246 files confined to `blueprint/evidence/continuation-class-b88d/`. No other path differs from main. There are 254 additions and 18 modifications; all 18 modifications are in the owned evidence directory.

I separately looked up every one of these 272 paths in the owned checkpoint `792602fb278d59e4cd96daae6eea2581e7119198`. Exactly 269 have the identical checkpoint blob. The only three additions beyond that checkpoint are the reviewed compiled-contract acceptance, its binding JSON, and publication-acceptance-d834.json. This matches the reported 270-path owned delta with its temporary launcher omitted, followed by three acceptance documents.

The candidate has exactly the two stated parents, in order: owned checkpoint `792602fb278d59e4cd96daae6eea2581e7119198` and current main `916e927b6bdb9dde0f3dc155eb1594edf171711c`.

## Source and contribution binding

All 24 implementation blobs match the successful parent24 source inventory `f484efedb95f8acb6db3c725a58ed913a2a7b4f6` exactly. The audit is the unchanged `7f363b3e112cbd10fdbca8a73a3a36c6dded9294`; the manifest is the unchanged `11efbd49a3ae2507c49f3ee009746599b3f5d385`. I read the manifest and checked that its ordered roots are exactly the 24 implementation modules and its sole audit is ConservationParentJunctionB88dAudit: 25 requested roots in total.

I also independently resolved all 48 repository direct boundary-import paths recorded in that inventory: each matches its recorded blob. The remaining inventory boundary is a mathlib module, not a file in this repository; the exact locked package and toolchain manifests are preserved. No package source mutation is inferred or claimed.

| Implementation module suffix | Published and accepted source blob |
|---|---|
| OriginalPackedPlaneReadoutSources | `49bb964b21c77f845690d55c2c311ffbe1c40451` |
| OriginalMovingPlaneOccupiedUniform | `0ad1951e9285e1209fd9095ddd89306203bf81c7` |
| OriginalNativeInteriorNeckWholeMark | `3618b88ff30a2716396c2f7bbeb64288e2596c74` |
| OriginalMovingPlaneVacantWholeMark | `4854fcd18f688817b339240a67e7b3f275821c47` |
| OriginalPackedPlaneVacantWholeMark | `fe40f51eb4bf349b8da35797afaf4e0a57d98c24` |
| OriginalPackedPlaneProbeLimit | `e0a67c0e3db7f598866a484e8dbd3324b7cdbfde` |
| OriginalPackedPlaneJunctionProbe | `8f9bf077ad12b9a99faf92ac45025bd855d3e91c` |
| OriginalCylindricalPlaneJunction | `36795409e18b028df1a5f72b576f5b98842d4683` |
| OriginalDiscParentInteriorJunction | `bf081deda0d234d40e812efc210153fc676e1d98` |
| OriginalMixedClearanceParentMark | `8689c5ed38479d26657ccc7e9b67dcae21afb838` |
| OriginalMixedClearanceProbeLimit | `be42616d50046ed3bd314f547e6eb2fae4fe0ab0` |
| OriginalMixedNarrowProbeLimit | `1f6c65fbc38985d3ce2d65345da34bba51e1f10d` |
| OriginalMixedWideBandSources | `61bcd5fc5e1fe7dcdd89942b8fad615baaaa3b99` |
| OriginalMixedWideReadoutSources | `b21c6524538023398a7fe2d6b98f53bbdd1c4825` |
| OriginalMixedWideOccupiedLimit | `1036c62ee9b329c3d718d5e399cda5dc70a0ed76` |
| OriginalMixedWideVacantLimit | `009307923e0e6cf74e974bb4bbe3d04584e2a52e` |
| OriginalMixedWideJunctionProbe | `91b416d12405097f9c5cdba85af502e3406dbda3` |
| OriginalMixedWideActualProbeLimit | `0527fae883861fed92a9892520ea09d7f18207c8` |
| OriginalDiscParentZeroJunction | `d0fe530ccf8105c9e6897e8df6477aa8a47e75ae` |
| OriginalInternalDiscJunctionProbe | `fcc41b3293c8db18b5a03305c46c74f208a86445` |
| OriginalDiscParentBoundaryJunction | `60ea928cdf4633c933bddbd717a220173784c7b8` |
| OriginalCylindricalCommonJunction | `68195e8de4fdd1a70fa2671515535eb863fd1833` |
| OriginalAllChildExteriorJunction | `e8b17837948a81a7a99e150aa18bd2cad4fbe134` |
| OriginalParentDomainExteriorJunction | `8ce33bf0dcd0c1a51a596f81391926b21e347b21` |

## Protected and peer content

The entire `.github` tree is byte-for-byte identical to current main, SHA `5aab3735e66927fe9b52b15157913f42243f1f06`. I read its recursive workflow entries: the temporary parent-junction launcher is absent; the protected lean-ci.yml remains `9e81e5fcfde86b1f6cfe5fe24a2a33f241cc1e3d`. All peer workflows are preserved.

The entire `tools` and `paper` trees are identical to current main. The root Lean import file, AGENTS.md, README, docs, archive, and all other root files except the three deliberately changed subtrees are identical. Inside `blueprint`, only the owned evidence directory changes; the action catalogue, blueprint controllers, and peer records are preserved. The lakefile, package lock and toolchain files retain respectively `8ca984471b85e5b56644f7aa12d55f988beb7f58`, `91cb985e775b02a98ea5f72c4c696893702c6e03`, and `00f848359b1cdaf7c12cd6b7acc5b4364752e154`.

## Acceptance scope

The accepted execution remains source `d8347a99b316ba28743dcffa0cdb74a1311b5b6e`, run 48661574187, job 149563576792, as bound by publication receipt `1a8e91efaca961fab880b9e6b1dfeaa91e46d942` and its cited independent raw/compiled receipts. The integration candidate preserves those exact 25 source/audit blobs and their declared boundary/pin inputs while retaining current peer additions.

This publication covers original bubble-to-bubble parent junctions. Root26 and the forest/collar drafts remain separate validation stages. The full action requires compact and moving comparisons and remains Open. I found no integration blocker in this candidate. I performed no branch mutation.
