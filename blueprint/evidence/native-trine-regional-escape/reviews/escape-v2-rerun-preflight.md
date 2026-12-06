# Independent preflight of the corrected first compact-escape rerun

Date: 6 December 2026. Reviewer: `frontier_review`, independent of the helper author. This review read source, compared bytes/ASTs and immutable Git blobs, and inspected the root-collected failed-run provider/log records. It did not execute a hosted helper, Lean compiler, artifact acceptance path, or metadata integration.

## Verdict

**PASS for publication of this exact rerun recipe.** No concrete issue was found. The failed first run is represented exclusively as a source of guarded per-module build progress, not accepted proof evidence. All five owned roots must be compiled freshly and strictly in the successor run. A successful successor run and independent full-archive review are still required before acceptance.

## Exact bindings

| Item | Binding |
|---|---|
| Corrected immutable proof | `606d2ee896863f8fd3dd06431d2fc5ab3e766b1f` |
| `build/verify_escape_candidate_v2.py` SHA256 | `bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe` |
| `build/escape-v2-hosted-publication.json` SHA256 | `e90e17963ae5e48bad520cc2dbc4af9419e279bd0e2522a19b50a0e28c8ec778` |
| `build/prepare_escape_rerun_v2.py` SHA256 | `b3b001c8af0564c4eb3d5f6f467bd504beea93961336c771561af8108541b7be` |
| New `expected-sources.json` SHA256 | `92ff5ddd56afdc979927e3261972a256efdfae7a72e0d8c9986e124d99a359ab` |
| New workflow SHA256 | `943b0214b5692f65c9304c7474ec867c5e3b4d1fd21ec027bf226b6ec5a60b12` |
| Failed predecessor provider JSON SHA256 | `a66ff3fb6df41025206e75c67a2c56b453e4cd00d96870ce9e108d4d2acebbc9` |
| Failed predecessor full job log SHA256 | `5028e160c38246577b05ae88b750cd808065ab279328b58d7fe6d7ce3b015814` |

The new helper tree is `build/hosted-escape-v2/.github`, with scripts under `scripts/trine-compact-escape-v2/`. I independently checked every one of the eleven publication rows against its actual file bytes and recorded SHA256, and checked all five source hashes against the immutable proof's Git blobs. The target order and audit identity are unchanged. Only the Selected source hash differs from the original five-root source inventory, now `b7df0cb99b2d50ed25112da86a11e15e4d22e9409641d505ab8244be344242f9`. The separate exact namespace-fix review is `reviews/hilbert-parameter-qualification-fix.md`, SHA256 `a153d8b7fc853f7804f753b25600f053f1ec61431a5b267f4de417dc8e124736`.

## Failed checkpoint: provenance and limits

The predecessor is run `47662202030`, attempt 1, job `146122052731`, helper `5be5b74eab21626d21782a3aa2dc1f89041486cb`, proof `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6`. The provider record reports a failed run and failed strict compiler step. The log shows the Selected source's two unresolved `HilbertParameters` diagnostics and explicit `NO_MEMORY_RETRY` for that owned target. The checkpoint-mark and checkpoint-save steps succeeded, and the log records exactly:

```text
trine-compact-escape-v1-linux-x64-ecb52-run-47662202030-attempt-1
```

The preparation helper requires those exact identities and failure state, the successful mark/save steps, the exact save message and the owned no-retry diagnostic. Its observation records `failed-run-progress-only-not-acceptance` and binds the provider/log hashes. The spec pins the exact predecessor marker, including old proof, original baseline, compiler, run and attempt. The independent v2 verifier checks this exact key, marker, and provenance as literals as well as against the archived marker.

The preparation helper refuses to replace an existing rerun directory, verifier, or publication payload. It verifies all original helper bytes against their published immutable commit before constructing the successor. This review did not execute that preparation helper; its already produced files were independently inspected.

The failed run's overall failure neither authorizes acceptance nor weakens an individual receipt check. Any unbuilt, failed, changed-source, changed-child or incomplete output remains ineligible for reuse under the original builder. No failed-run candidate is passed to the successful-artifact acceptance path.

## Five fresh owned roots and unchanged inherited checks

The root inventory remains five roots, four implementation origins, 13 public theorem heads and 30 owned output parts. `run_validation.py` first archives/deletes each owned receipt and removes every owned six-part artifact. It then invokes the original queue with all five roots in the strict target set, requires their current strict receipts, validates the full changed-source replay closure, and rechecks the exact owned-source hashes before writing a candidate.

The builder `lean_build.py`, source replay policy `source_policy.py`, target inventory and external bootstrap are byte-identical to the frozen first recipe. The builder remains SHA256 `62a1c38b970769a2c2702693f737ea8abb0f976ce7aa3428f8839708fc95f106`; source policy remains `f26a300e75a16f7a9141268428e7ba72451467003d34744c83bc8bf11a383cef`.

I compared the independent verifier functions: all non-main function ASTs are unchanged from the frozen `3f7ca85687d801e528504f1c20b6ef11f3fe45f36299aefac06537660d1819da` verifier. The main changes are the new script/artifact/schema paths and additional exact corrected-proof and predecessor-provenance checks. Thus the original exact memory budgets and full inherited-only one-shot envelope remain enforced independently; no automatic retry of an owned root is allowed. No strict flag, kernel/resource recipe, recursive receipt/output check, source/config/environment binding, source-replay condition, or builder/target binding was relaxed.

## Hosted isolation, transport and acceptance separation

The workflow remains the single existing `.github/workflows/trine-compact-escape-validation.yml` on the same dedicated validation PR branch and base. The same repository/head/base/event and GitHub-hosted disposable-runner guards remain. The only workspace-ownership change is the successor marker's epoch-specific filename. No shared local session or sibling cache is used.

Restoration names the exact failed-run key, requires a cache hit, and checks the matched key. There is no restore fallback. The validation helper requires exact restored-marker equality before any queue work. The workflow packages the evidence while that predecessor marker is still present, so the verifier's archived-marker check binds what was restored; only afterward does the job stamp and save its own distinct v2 progress marker/cache. The successor artifact name and schemas are distinct from the failed first epoch.

The v2 verifier still requires a complete current candidate, fresh strict owned receipts, all 30 actual output parts, full recursive/source/audit checks, and independently collected successful current provider run/job/artifact identities and archive digest. It does not interpret the predecessor's failed status as current success.

I also independently compared all eleven original helper files to their Git blobs at `5be5b74eab21626d21782a3aa2dc1f89041486cb` and rehashed the original verifier: unchanged. Historical failed-run evidence remains historical. This review authorizes the exact rerun preparation for publication; it grants no proof or blueprint acceptance.

