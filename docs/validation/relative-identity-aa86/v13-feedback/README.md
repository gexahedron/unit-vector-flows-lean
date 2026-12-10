# Exact V13 identity regularity compiler feedback

This packet preserves diagnostic evidence for proof source `688b8046af161c69431035ddbeb714a6d1b4ec11`, helper `3937973b0c96f7d52753c26ce740909a69be9288`, [run 48519803543](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48519803543), attempt 1, job `149059260925`. The run completed with failure at 10:14:45 UTC on 2026-12-10. It does not validate later source changes.

## Actual result

All sixty-four allowed dependency targets and all eleven guarded dependency stages passed, and the complete non-owned import boundary passed. Thirteen owned incremental checks passed. SelectedIdentityAdoption failed under the unchanged `--wfail` gate, and MovingSelectedAttachment remained blocked. All guarded inputs remained stable. Full fresh compilation, exhaustive Audit and the runtime verifier did not run; the action remains Open.

The SelectedIdentityAdoption log reports only three linter warnings: at line 374:84, the unused `<;>` suffix; at 374:88, `ring` is never executed, reported by the unused/unreachable tactic linters. The log contains no type or kernel error. The compiler gate still failed, so this is not an accepted incremental pass. The exact failure log is `raw/proof-evidence/logs/owned-14-SelectedIdentityAdoption-build.log`, 3,383 bytes, SHA256 `6faacf81affaefaa2ef6853c7ee589e37c2a093042defcaffb5bed25a0378588`.

The checked contribution remains fifteen implementation origins, eighty-one public heads, eleven expanded definitions and sixteen fresh roots including Audit. All eighty guarded source Git blobs and SHA256 hashes, five configuration/controller bindings and four verifier inputs are reconciled with the immutable source.

## Complete small-artifact transport

| Archive | GitHub artifact | Bytes | SHA256 |
| --- | ---: | ---: | --- |
| Diagnostic | 16392686656 | 4,978,042 | `cfcf31936719bb3055baf676ce1f519ea5c31e8103012973639b5d5c7193d39c` |
| Status | 16392472317 | 16,801 | `1b8100331c6283e25d257943b533e662cf3582a8e03e19c63a17e3822a754393` |

Both whole ZIPs were authenticated against GitHub metadata and every member was completely CRC/SHA256 checked before use. All 181 diagnostic text bodies and three status bodies are retained exactly. The sole omitted body is the large `donor-checkpoint.json` map; its header, complete original hash/size and map-entry counts are preserved in `donor-checkpoint-summary.json`. The original body remains in the complete authenticated diagnostic archive.

The diagnostic and status guards are byte-identical, SHA256 `ff1df6dea0392b7468ea24d64b8e08d3f59e4f575632cba6ffd7bbaed810d98c`. All 177 guard-required proof bodies are present. Twenty-five common-controller plan/summary/incremental-log receipt sets agree with their exact roots, source hashes, identity and exit code; each build used `--wfail`. Twenty-six of twenty-seven native probes passed; the failed owned import probe accounts for the downstream block.

The complete final producer job log is retained as `producer-job.log`: 126,475 bytes, SHA256 `1a79fc41aafe7ae93afcc875151b9fc119f26a8a30864719cb30581a780b4e56`. Initial diagnostic recovery and final producer verification are distinguished in the receipts.

## Additional read-only recovery

An executor outage interrupted metadata/packet preparation after both ZIPs had been authenticated. The authorized separate [reader run 48524122200](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48524122200), commit `f2f64f18ba28808e1adde81ae44244a069517f7b`, attempt 1, job `149074232336`, subsequently completed successfully.

The receiver verified its complete stream: 825,054 decoded-log bytes, SHA256 `523ac56de51b3fe4655b5b6ccf14e2ab01b6f9ed8ef9c3010819bd2959c4198c`; 599 protocol events, 215 raw-byte chunks, 190 complete bodies and terminal completeness. Chunks were reassembled as raw bytes before UTF-8 decoding. All body hashes, both member manifests and all 177 required proof bodies match. Both guards and the failure log agree with the direct archive recovery. `reader-stream-verification.json` records the exact reader/producer identities and verification counts. Reader success is transport evidence only.

The pinned, previously reviewed reader functions `inspect_zip` and `verify_guard_coverage` were also reused locally for direct verification. Their exact implementation and input bindings are retained under `metadata/`. Independent review remains separate from this receiver's report.

## Native progress is separate

GitHub reports native artifact `16393021580`, 3,644,868,162 bytes, SHA256 `b37e7363293ba0f0ca36a4dfe5e0b1ab1430826fb8a1df9b598f11ec041ac183`. The authenticated status records inner `checkpoint.tar.gz`, 3,644,867,804 bytes, SHA256 `90f24c8db5f44b5382fee1b7188d494207fda1e111bbcb0a8130f3b08cf01ed0`; the packing receipt reports 102,123 files. No native archive was downloaded locally. Any later reuse must verify complete outer and inner bytes, producer/source/marker identity and compiler/configuration compatibility before unchanged common admission.

Source review, native cache admission, current compilation, exhaustive audit reconciliation and mathematical contract acceptance remain separate.
