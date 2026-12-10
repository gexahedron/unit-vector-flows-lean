# Independent non-author review: isolated five-owner analytic diagnostic

## Verdict and boundary

**GO for the diagnostic infrastructure at `3b4cec3638f561a2feeeb8c4b007ce6a04422492`, at source level only. No concrete blocking defect was found in its workflow, audit inventory, source binding, cache handoff, or bounded evidence packaging.**

This exact candidate remains **untriggered** under root's current direction. During this review, build_cache reported incremental compiler failures in the pinned `5336250` versions of LinearSlice and ReferenceComponentTest; root is arranging their repairs. I did not run Lean or independently adjudicate those separate runtime logs in this infrastructure review. The infrastructure verdict is not a claim that those sources elaborate.

The new audit has not been accepted from an actual fresh transcript by this review. A later source/base-pin revision requires an explicit narrow recheck. The existing **258-head primary** and **265-head integration** audits, their expanded bodies, complete fresh evidence, and independent mathematical/elaborated-type review remain necessary. A successful six-root diagnostic would be partial progress on five implementation owners.

I authored none of the five implementation files, this diagnostic audit, workflow, manifest, or helper. I read the repository instructions and inspected actual source and immutable Git objects. I executed no Lean compiler, build, source repair, runtime/cache mutation, or active-ref change. This report is the only additive review artifact created by me for this task.

## Immutable objects and preservation

Reviewed source: [`3b4cec3638f561a2feeeb8c4b007ce6a04422492`](https://github.com/gexahedron/unit-vector-flows-lean/commit/3b4cec3638f561a2feeeb8c4b007ce6a04422492).

- Tree: `c52fd90c0780f70a36f89323ef4a9b94200ea43f`.
- Sole parent: `c8ca2835ff312207b3fa1c49fc71cdcda916689e`.
- Parent tree: `a13de59c4edb27c8ece854ab717b99fa2f2ade4e`.
- Implementation source pin: `5336250ded286a375a9cabe30af952e0053f573a`.
- Staging branch: `codex/continuation-phase-analytic-review-0b33`.
- Intended execution branch: `codex/continuation-phase-analytic-validation-0b33`.

I independently traversed the differing Git trees, fetching 22 tree objects and comparing every old entry's path, type, mode, and blob/subtree identity. **All pre-existing parent content and modes are preserved.** There are exactly these four regular-mode `100644` additions, with no modifications or deletions:

| Added file | Blob |
| --- | --- |
| `.github/workflows/continuation-analytic-check-0b33.yml` | `20f3795df24994cad4f899d72ef372746922fd6c` |
| `JainFirst/Unconditional/ContinuationPhysicalPhase/AnalyticAudit.lean` | `5a2011934b4711a63659bcf238ef40c411cfe64a` |
| `ci/lean/diagnostics/continuation-physical-phase-analytic-0b33.json` | `537e10c3f9e229495d2e05ce420267d30072930f` |
| `tools/lean/continuation_analytic_evidence_0b33.py` | `4ebe90d8c86508898c2d05019ac288eda6c397e4` |

Consequently the existing 33 implementation modules, full Audit, NativeCoreAudit, primary manifest, all existing workflows, shared build/gate code, configuration, and paper remain byte- and mode-identical to the parent. I fetched all four new remote files and compared them byte-for-byte with the reviewed draft.

## Exact source and audit scope

The five candidate implementation blobs are the actual published `5336250` blobs:

| Owner | Blob | Required heads |
| --- | --- | ---: |
| ComponentTest | `e2517199b9e10a8ad08f5a7896252c96bef1fb63` | 2 |
| DualContinuity | `678a040965cf84b1b6fc93ea8604eade0cbdc1ff` | 4 |
| LinearSlice | `ef85aa1448a4db5f1cc494fcb1b547ae9b9e25cf` | 8 |
| PhysicalPullback | `64e54bf01365b5d12a6e5c13cea10f73e62a03ad` | 4 |
| ReferenceComponentTest | `03ed59a0f6246f78a86d16fcf0953daeb5bd37ad` | 13 |

I recomputed all five source SHA256 values and matched them to the helper's literal pins. I also checked every other hardcoded pin: the new audit and manifest, common ci.py and lean_gate.py, all three configuration files, original native bootstrap helper/manifest, and full Audit. **All 15 pins match actual fetched content.**

The focused audit's 31 required rows are exactly the ordered five-owner restriction of full Audit blob `d55f28b55dc63b84199402ab719f28422d5b1d13`: **29 theorems and two definitions**. The two expanded definition bodies are `componentPhaseWindow` and `referencePhaseCovector`. Both direct-public imports and direct import-all imports name exactly the five owners.

The checker from `for contractName in contractDefinitions do` to end-of-file is byte-identical to the full Audit, with SHA256:

`27c73ecdb4461600c4901c51904814c4a401422f8f103d1d689d2b9d0fa5fbff`.

It retains actual-module ownership and declaration-kind checks; public/export visibility; closed elaborated types and definition bodies; complete printing with omission rejection; enumeration of every declaration from each actual owner, including private/generated declarations; and recursive axiom collection restricted to `propext`, `Classical.choice`, and `Quot.sound`. No unrelated audit stands in for these five owners.

The manifest explicitly states diagnostic-only scope and `full_action_acceptance: false`. The common driver's nonempty-audit guards remain intact. The planned strict root set is the five implementation owners plus the genuine AnalyticAudit leaf, without `--base`, changed-path expansion, or a whole-project claim.

## Execution isolation, resources, and cache provenance

The workflow's push trigger names only the intended execution branch. Manual dispatch is additionally constrained by the job's exact repository/ref guard. The staging review branch cannot run this job. The concurrency group is distinct; `cancel-in-progress: false` leaves existing full checks intact. Permissions are read-only for contents/actions, and checkout does not persist credentials.

The actual common build command remains:

```text
python3 tools/lean/ci.py build --plan .lean-ci/plan.json
  --jobs 1 --memory-mib 10000 --fresh
```

It is wrapped in `timeout --signal=TERM --kill-after=90s 170m`, within a 190-minute build step and 330-minute job. The explicit step limits total 319 minutes; the earlier TERM deadline provides additional cleanup margin. Shell stages use `set -euo pipefail`, so tee does not replace a failed compiler/bootstrap exit status. The common ci.py signal handler, child-process-group cleanup, interrupted summary/latest writing, original gate, fresh namespace, warning policy, and receipt algorithms are unchanged. No new cleanup algorithm is substituted.

Cache restore/save keys retain the actual common ABI identity, with a unique analytic-five producer suffix and compatible existing restore prefixes. Original Lake/common validation remains responsible for cache eligibility. Locked package setup retains the configuration diff check.

On an actual cache miss, the workflow creates the **original native diagnostic plan solely for the unchanged native bootstrap helper**, preserves it as staging evidence, and then regenerates and rebinds the genuine focused plan before building. It does not label the native audit as an audit of these five sources.

I separately fetched live GitHub metadata for the bootstrap producer and artifact. It matches the original helper's pins: successful main push run `48169698680`, attempt 1, source `8dff0128950400292d98f16e584be93e058ac31e`, workflow `.github/workflows/lean-ci.yml`; artifact `16223281123`, name `lean-checkpoint-1`, 3,599,096,777 bytes, unexpired, with the expected SHA256 artifact digest. I did not download or restore that archive. At execution time the unchanged helper still checks archive bytes/checksum, inventory, producer, disk headroom, and delegates archive admission to the original common restore/ABI checks.

## Honest success and failure evidence

The helper snapshots actual source and event provenance before setup. Its binding checks the exact repository/ref and event checkout, requires the entire base-to-HEAD delta to be exactly the four additions, rejects tracked worktree changes, and checks all literal source/infrastructure hashes.

The packer does not require latest.json or treat the active plan as authoritative. It preserves the focused plan separately and retains an active temporary native plan only as raw staging evidence. A restored historical run is ineligible unless its complete plan equals this event's focused plan. With no focused common build record, the packet reports that fact and keeps `complete_fresh_receipts: false`; it creates no synthetic records.

A complete result additionally requires the common successful strict status, no source/identity validation errors, exactly all six distinct common receipts and the correct audit list, stable inherited inputs, and for every root a passed/zero/stable receipt with the exact source/compiler hashes. It rehashes the six required output companions per root and each full module log. Actual common results, commands, inherited provenance, summary, available logs, and owned outputs are preserved.

The packet excludes dependency payloads, limits both total inputs and compressed transfer to 192 MiB, records file sizes/SHA256 values, and checks files for changes during archive creation. The workflow packages before cache saving. Source/identity validation errors are written into an honest packet before the helper exits unsuccessfully; upload is conditioned on the completed archive sidecar, rather than a successful pack-step status. Thus ordinary pre-build, bootstrap, proof, timeout, and recorded validation failures remain distinguishable from completed fresh checks.

This is source review of those paths, not a claim that every external Actions failure or future archive-size limit can always yield an artifact.

## Required next boundary

The current exact candidate is intentionally held while the separately reported proof-source failures are repaired. Recheck any changed proof/base pins and resulting four-file recipe before execution publication. Thereafter inspect actual hosted provenance, complete compiler receipts and output hashes, the 31 printed elaborated types, both expanded bodies, actual-origin census, and recursive axiom transcript.

Even a fully successful focused packet cannot close the action, establish the entire continuation contract, or replace the untouched 258-head primary and 265-head integration audits.
