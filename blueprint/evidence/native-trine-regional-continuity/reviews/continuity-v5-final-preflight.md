# Independent final continuity-v5 publication preflight

Date: 6 December 2026. Reviewer: `frontier_review`, independently of the helper and verifier author. This review reads source and compares exact bytes; it does not execute hosted helpers, the Lean compiler, artifact acceptance, metadata integration or packaging.

## Verdict

**PASS for the root-delegated publication of the exact reviewed v5 payload to the existing dedicated validation PR25.** This is permission to run the next strict validation recipe under the existing authorization. It is not compiler or artifact acceptance and changes no blueprint status.

The exact current proof is `d010a74756087defeed24f3642741535cae8a0d6`, tree `ceffe1629610cfc077501b1a6e522826c43cdaf2`. The complete current source/status review is `reviews/coherent-bridges-and-producer-alias-corrected.md`, SHA256 `0c345e5f6b5dc604b484bb2a5d32b81fadedbdc3cc254341f5cee6029ca4bb15`. The independent one-name correction review is `reviews/continuity-consumer-sub-apply-delta.md`, SHA256 `9ce11e35a986f64d19d8e073026950e1deedb280f0f7a329b815e95e30cc861d`.

The sole source delta from the v4 proof is the compiler-prescribed replacement of `BoundedContinuousFunction.sub_apply` by its existing alias target `sub_apply`. The current consumer hash is `3d23f713348459ebdaa9d7f23f555e3d390a6071e2b2e2b4acd4e6f757aac3dd`. The other six owned source files and all public mathematical statements are unchanged. The earlier Tube repair remains included at SHA256 `55f555f49e76323d93e8e8d05e3e9f0e91981fb64c593e58e84afce6fd5dfe3e`.

## Frozen publication inputs

All paths are relative to `/workspace/scratch/ecb52ac89d85/`.

| File | SHA256 |
|---|---|
| `build/continuity-v5-hosted-publication.json` | `2be2efdf1b95d09cf310c6ecf2db22493ff8c5b0065d96c8fc56e57deeb905f2` |
| `build/hosted-continuity-v5/.github/scripts/trine-native-continuity-v5/expected-sources.json` | `2ebd699bf54357c69b516ba900a00d2cb2b8b7c5f5f157bcbf1c00fc634f96d7` |
| `build/verify_continuity_candidate_v5.py` | `4f14d1d1e6d860afef3e6b5d1a10fb823475c49bf297c3337f3cbe4f0fa047a4` |
| `build/pin_continuity_proof_v5.py` | `96dce49ef335e1d6b40c5ac6c2de18f4075f4a2ca5e888566719d64092678c8e` |

I checked all eleven payload entries against their local helper files, including exact UTF-8 content, byte hashes, unique paths and the absence of extra files. I rehashed every one of the seven source blobs directly from the immutable Git object and compared it with the published-source specification. The specification, target list and verifier contain the same seven roots in the same order.

I independently parsed the verifier's literal public inventory and compared it with the immutable Lean audit: six implementation origins, 24 exact public heads, 20 theorems and four definitions. Both original TrineAmbient names and coherent-producer namespace names agree. The seven roots each require all six binary output parts, giving 42 owned parts.

## Exact recipe delta and unchanged gates

Relative to v4, the four core files `lean_build.py`, `source_policy.py`, `targets.txt` and `bootstrap_external.py` are byte-identical. All ten non-main functions in the independent verifier have identical syntax trees. The main verifier changes only the immutable source pin and the epoch-specific script path, artifact name and candidate/manifest/result schemas. The pin helper changes only its exact source pin and destination paths/epoch labels.

The workflow still replaces the same existing workflow file on the same PR25 head/base, with the same same-repository branch guard and disposable-hosted-workspace protections. Apart from source hashes, the remaining helper differences are v5 labels, owned-workspace marker paths and artifact/cache epoch names. No local or shared session is authorized for hosted-helper execution.

Every owned root's current receipt and six outputs are removed before validation, and all seven roots compile freshly with strict warnings. Owned targets remain ineligible for automatic memory retries. Normal memory budgets and the bounded inherited-only retry envelope are unchanged, including exact diagnostic/history bindings, stable source/configuration/environment, same producer identities, no competing workers, minimum available memory and recursive replay stability. Both current-run and inherited prerequisite retry envelopes will need to pass the frozen verifier when a real candidate exists.

Source snapshots, exact direct-import receipt/output bindings, complete changed-source descendant replay, recursive project receipts, builder/target inventory hashes, official external-cache provenance, actual-origin/private/generated declaration coverage, required public owners/kinds and standard-three-axiom restrictions remain enforced. The new name correction does not weaken compiler flags or any acceptance check.

## Unchanged accepted predecessor

The only restore key remains `trine-compact-escape-v2-linux-x64-ecb52-run-47674423862-attempt-1`. The complete checkpoint marker is byte-for-byte the v4 reviewed marker: accepted first proof `606d2ee896863f8fd3dd06431d2fc5ab3e766b1f`, run `47674423862`, attempt `1`, original baseline `1cabafaff1e8a0c9833e419511dd08a774218a27`, compiler SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` and its mandatory source/receipt replay scope.

The payload's entire checkpoint observation equals the reviewed v4 observation. I rehashed the actual accepted-first provider metadata and saved-job log: `d9c31739e63357aa685a5a026a552386eb00a95f2065414a55a3ddb7dd196dc3` and `b74bf7bb9515d4a73f5b43cf66e779529f721e1cbcf3b9b33ab54f3a96fa04e6`. The exact restore match, fail-on-miss and complete-marker equality checks are unchanged. There is no restore-prefix fallback. The failed continuity-v4 cache is intentionally unused.

## Preservation and pending acceptance

The first compact-escape final review remains `b29333bf78fe84a6cb2d79d32d13d5b529e92160a6629e2c77dc9d369026d4b7`, its independent attestation remains `8b02e51f5cbcf9246917eb21964f23b171a5009dd139fd17941c24cc0ed0690d`, and its frozen verifier remains `bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe`. I checked these exact bytes again. The v4 payload `17f7e259535a3ec7d3a8e26863b547b2fe55f06e807673185cdc27265ae1b88b` and verifier `24a482e6acb3cd06aa62b8c614b6ac1ec8387c49e20e867cc369c0293ff2cc5f` are also unchanged historical files.

The failed first compact-escape attempt, failed continuity-v2 and failed continuity-v4 remain unaccepted history. No continuity archive has been accepted. After publication, the exact published eleven helper blobs and the new helper/run/job/workflow identities must be checked. Only an authenticated successful run plus frozen-verifier PASS and independent inspection of the complete actual archive can support integration. The same-C Conditional recommendation and every existing mathematical prerequisite remain unchanged.
