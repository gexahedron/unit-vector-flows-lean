# Ninth validation candidate: bounded source, integration and control review

Status: PASS for exact source/tree/control identity only. Compilation, the fresh gate, runtime source/import receipts and mathematical audit acceptance remain pending. The CoherentAdapter repair was authored by this reviewer and independently source-reviewed by ci_monitor; this record is the bounded verification of its publication and actual prospective integration.

## Commit identities

| Role | Commit | Tree | Parent(s), in stored order |
| --- | --- | --- | --- |
| Owned source | `463e5c55cdd734b151fee2939de610fc7743cc86` | `ac0db49f4c43070c4d3b1c64e1226acbebdc3d7d` | `a646fe6e5a7bb0a1fe9ed9065686435322bd6a8c` |
| Ninth validation head | `12be51bde217f412e10c831249555a2580cc072b` | `aad361d020f63bedf32829205931e3dfae9bf69a` | `80324213d30a46a4715e3713d9fb47192de17345` |
| Actual GitHub prospective integration for draft PR #197 | `3511fd1c3d4ef3adcde5563e7d1cd165bee0396d` | `aad361d020f63bedf32829205931e3dfae9bf69a` | frozen base `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`, then ninth head `12be51bde217f412e10c831249555a2580cc072b` |

The individual Git commit objects were fetched. The owned parent's tree was separately checked as `3ec11973ad79a8e4c6d9914d7748df45e02e788b`. PR metadata reports the exact ninth head, the unchanged frozen base, draft status, and the integration above. The prospective integration tree is byte-identical by Git identity to the ninth head tree. This identifies the proposed integration; the actual runner checkout and printed producer identity still require runtime evidence.

## Complete bounded tree deltas

The eighth validation tree `c1533ec106ec41cc01df1b657f52fce35c7db792` and ninth tree were compared using complete nonrecursive Git trees, descending only changed subtrees. All returned trees were nontruncated. Seven changed tree pairs expose exactly two changed leaves:

| Path | Previous Git blob | New Git blob |
| --- | --- | --- |
| `JainFirst/Unconditional/ContinuationNativeContinuity/CoherentAdapter.lean` | `05a7946d4aedbc51f29261d2ef880f93a78e83e0` | `e6dd19e5776002679ee74f99c03f7a091799276a` |
| `docs/validation/continuation-native-continuity-440d/frozen-validation-static-inputs-v8.json` | absent | `9d9468a6d56a5749234c1f513be2c71c57af76ce` |

Four changed tree pairs for the owned source commit against its parent expose exactly the same single CoherentAdapter source replacement. Its native-continuity namespace tree is `a0ebe392b1846d37d679eb40388df1fc8a952e76`, equal in owned source and validation. Existing v7 static metadata is retained unchanged.

This is a complete changed-tree comparison, not a capped GitHub file comparison. No unchanged 109 source bodies were downloaded or rehashed again. Their immutable Git identities are unchanged from the earlier reviewed union, and all 109 corresponding SHA-256 values in the static map were compared equal.

## Repaired source binding

The new CoherentAdapter blob is 11,876 UTF-8 bytes with SHA-256:

`fbbbb49153d6c781b12764b501f07d2b46bb4e5d6bf38de8873361fc017ab968`.

The created candidate was fetched back byte-identically before publication, and both published trees refer to that exact blob. There are four proof-only replacement blocks. All three public theorem statement texts and the entire middle theorem are unchanged; no public head, import, option, assumption, witness, state, gauge, physical phase, common threshold, regional set or target map was altered.

The detailed authored source/API review is `4cc192c8961ed9d0640742c2f154964674baa11e` (9,010 bytes, SHA-256 `a475a6914838697d017c21b00f63baeb4f686ca2267944b52028ef511bc1269c`). Independent ci_monitor review `f7694268ef502e84707bc7954b9a97b07a1eef61` was fetched and its SHA-256 verified as `d06a04e1916dbf464d708ce3772fbba9eff98720ef42b0e7ce7be61eeb4ebea0` (4,111 bytes).

## Static v8 reconciliation

The complete v8 blob is `9d9468a6d56a5749234c1f513be2c71c57af76ce`, 63,027 UTF-8 bytes, SHA-256:

`2a60a2faeb2efd7af1226834be492342b89f8f3faf34b7bc2d53043e52d2deb1`.

The recursively compared v7-to-v8 JSON delta consists only of the ninth-candidate status text, the owned source commit, its nine source-commit labels, the single CoherentAdapter Git/SHA binding in both maps, and the consolidated owned override preserving the prior `0400500d6c9b0731db78712380c1364359d945ad` repair history. Original owned source `1045d46ca0e69beb9ca1e0b72592a1c32690acad` remains recorded. All nine owned labels were independently matched to the actual owned namespace tree; every binding's SHA field matches the parallel source-SHA map.

The source set remains exactly 110 entries, with nine owned roots and the singleton audit `JainFirst.Unconditional.ContinuationNativeContinuity.Audit`. The expected action, ordered expected-root array, owned-root array, audit array, compiler/configuration identity, all peer source pins/overrides, frozen base and progress donor remain unchanged. The eleven coherent source bindings still use `534daa4cb0c2d53408b2973c7d3ee602b949f187`. The static map is not a completed-run pin set or a successful proof receipt.

## Unchanged controls and scope

By the complete tree delta, all active workflow, gate, controller, contribution-manifest, lockfile, toolchain, policy, paper and blueprint bytes remain unchanged. In particular:

- Workflow: `376b099d444a2f1beb703ad346ab1785713a246c`, SHA-256 `0dd21ccd4aefeb0e75e15a04864e67eecfffe830e1b4f0c282b75013f579467b`.
- Common controller: `e54aab6a61d786c96d0ea94301f92240e4296ae5`.
- Common gate: `6ca3bf0ddf9629f721a4c1c494534d33da641d4b`.
- Owned contribution manifest: `c477bcac1ae4345dc10b6b3d759b1860c91b0a91`.
- Owned Audit source: `966e32d2a22a747ec5b4f4ecb50114cbb088b780`.
- The same failed-progress donor is recorded: run `48466934332/1`, artifact `16364624066`, outer ZIP size 3,659,887,345 bytes and SHA-256 `36fee0b8886188982ca92a95faffb4b0da022b947a90f8c7754c2129117496c7`. Its failure/progress status is retained; it is not promoted to fresh proof evidence.

The adapter's imports are unchanged, so the earlier complete import/source-union review remains applicable through this exact one-file proof-body delta. There is no new root or reduced check scope, heartbeat change, bypass, peer-source edit, new audit policy, action-status promotion, or access to the held original #134 archive.

The next acceptance step is the actual ninth producer's checkout/plan and compiler results, followed by the unmodified fresh gate, complete audit output, and exact receipt/import bindings. This source/control review does not substitute for them.
