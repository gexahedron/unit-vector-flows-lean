# Ordinary-splice integration review against main 26720ddb

**PASS for exact imported-source preservation at the stated main snapshot.** Adding the seven accepted ordinary-splice roots and their exact contribution manifest to this main does not alter any of the project source dependencies used by the accepted gate. This is a source-closure integration check, not a new compiler run or binary replay.

## Immutable snapshots and complete tree scope

Accepted proof: `0e2d5a7acaa1681f7e9e7fce921d92664c780691`, root tree `85db48d8932da71a044c87af059e7681eb756b8a`, project subtree `3f3a9542ed221a7ed53b414c174caff684d5e79b`.

Target main: `26720ddbff1c713fca17d8acbcf3a3062cc92008`, root tree `cf2fd7c9df95e6ef821c252feef2d77408b31672`, project subtree `46867bfed0b3e62cacc2efb5201c06e12932f252`.

I fetched the complete nontruncated recursive `JainFirst` trees for both snapshots: 10966 accepted-tree entries and 11298 main-tree entries. I did not use the capped GitHub commit-comparison file list as evidence of completeness.

Starting from the seven exact roots in the original accepted plan, I traversed every transitive project import using the previously reviewed nested-comment-aware import-header scanner, SHA256 `ccd786e401867b34d6020470d1610ad23bc5b0a38790c2edf4ec5132647da4c4`. Each source was read from the immutable accepted Git object with lazy fetching disabled, and its full Git blob OID was recomputed from the original bytes. The scanner includes ordinary, public and import-all declarations; unparsed import syntax fails rather than being silently skipped.

The resulting closure contains **3136 project modules: seven owned roots and 3129 imported project parents**. It also records 1085 distinct explicit external import names. The source/import/OID inventory is 1809932 bytes, SHA256 `5c5f0874e54f489d8601c9fdceb7e5a5c3168b4d1f49e8bb02e71d8d93aa9ce2`; it contains logical repository paths, source hashes and import edges, not compiled cache or recipe inventory.

## Result of the complete comparison

All **3129 imported project parents have identical Git blobs on target main**. None is deleted, modified or replaced. All seven owned roots are absent on target main, so their accepted bytes can be added without replacing an existing main implementation.

The complete accepted-to-main source-tree difference consists of those seven absent owned roots and exactly four modified existing source files. The four modifications are outside the computed transitive closure:

| Changed path under JainFirst/Unconditional/ContinuationLevelClass | Accepted blob | Main blob |
| --- | --- | --- |
| InteriorActualForestSphericalLeaf.lean | `dcb945708b4bccb533ad850d24b2d95729737c94` | `cb7b4afbce378e61cb14a1db5972c1a231b830c3` |
| InteriorFixedSphericalLeaf.lean | `d908176aa4563f31c4f55d866ed22e2672c0b113` | `4828c0682e741dd59a223a185197656f4e285439` |
| InteriorLeafActualSurgery.lean | `7e35a4b0da2c237705e54cd54ecc3deff57d5ab7` | `b50138467234c73af91b59a3e180e3a50f2a53a9` |
| InteriorLeafHomotopy.lean | `ee794dbe6fa2101a00a9113f06c8e406c4e35311` | `11de49c1d4047469a1731484024d384ed7fda7e5` |

Main also has 322 added project files. They do not enter the accepted closure: every imported existing module has unchanged source and therefore unchanged imports. The top-level `JainFirst.lean` blob is identical in the two snapshots.

## Compiler controls and peer changes

The three compiler/controller programs are byte-identical:

| Path | Common Git blob |
| --- | --- |
| tools/lean/ci.py | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| tools/lean/local_ci.py | `528600442d775a845dffb9cb97cd7526f4c868c1` |
| tools/lean/lean_gate.py | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |

The exact `lean-toolchain`, `lake-manifest.json` and `lakefile.toml` blobs also match. Thus the reviewed compiler/toolchain and locked external dependency configuration have not changed at this main snapshot.

Main's default `.github/workflows/lean-ci.yml` is a peer change and is **not identical**: accepted blob `d752b461f36e8ae883fd45f6b03cb2c743ed498a`, main blob `e0b977163e7c0807ed16a601cce58e8fb57b4c06`. It must be preserved. The successful historical gate remains bound to its separate immutable orchestration `97b709697ba589a5f215a4b8300eec3973746168` and workflow SHA256 `f463f1b24b2c70c4c099f29905453d7781df2e1484c69b0dc20770b74c5dd4eb`; this review does not identify that orchestration with the current default workflow.

I read current main's AGENTS instructions. Its newer blueprint/header/layout policy and the existing UI, blueprint, default-workflow and unrelated source changes are outside this contribution and must remain intact.

## Integration qualification

The original accepted run `48612366830/1` and independent acceptance review SHA256 `efbd30aa36d23d56553021d123b2bc1b77b8f45b91ebb5755dbfb79d97226c60` therefore retain their exact imported-source scope when the same seven roots are added to this main snapshot. No affected imported source was found that would require a changed-source integration compiler replay.

This finding is bound to main `26720ddb`. Before a merge, the integrator must preserve every current-main path and confirm that a newer main has not changed this closure or its pinned source controls. This review performs no merge, ref update, proof edit, compiler invocation or cache mutation, and it does not close the broader continuation action.
