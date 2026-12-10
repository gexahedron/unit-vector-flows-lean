# Exact V11 identity regularity compiler feedback

This packet preserves diagnostic evidence for proof source `a14704f62ecdfda050ceb353c2e7cb522b1807fe`, helper `a3ecbd7f68e1eba60a8191106835eb4cce33920a`, [run 48507908824](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48507908824), attempt 1, job `149018399842`. The run completed with failure at 09:03:45 UTC on 2026-12-10. It does not validate later source changes.

## Actual result

All sixty-four allowed dependency targets and all eleven guarded dependency stages passed. The complete non-owned import boundary passed. Twelve owned incremental checks passed, one failed, and two descendants were blocked. All guarded inputs remained stable. Full fresh compilation, exhaustive Audit and the runtime verifier did not run; the action remains Open.

ReferenceAdoption remains the sole attempted failure. Its exact log reports a line105 matrix equality whose basepoint is the original strip map rather than the reference physical map, a line198 trace-plane/frame application mismatch, a line199 proposition-instance style warning, a line204 dependent first-jet-bound mismatch, a line211 centre-frame mismatch between Fr.frame and Fr₀.frame, and an unresolved constructor goal at line98. SelectedIdentityAdoption and MovingSelectedAttachment were blocked at their import guards. The complete failure log is retained at `raw/proof-evidence/logs/owned-13-ReferenceAdoption-build.log` (8,195 bytes; SHA256 `a129d84991610aec3a59912091379f834a297e6244f1092af8051dfd28a773ba`), together with its exact common-controller receipt. This packet contains no source repair.

## Transport and checks

Both complete small ZIPs were downloaded and authenticated against separately queried GitHub artifact metadata. Every member was read completely with CRC and SHA256 checks after path, type and size validation. All eighty immutable source Git-blob and SHA256 bindings, five configuration bindings and four verifier inputs matched the guarded source. All 171 guard-listed proof bodies and receipts were present and hash-checked. Twenty-four common plan/summary/incremental-log receipts matched their exact source, compiler, roots and result. The outer common-controller logs retain the unchanged `--wfail` invocations. The diagnostic and status guards are byte-identical.

| Artifact | ZIP bytes | SHA256 |
| --- | ---: | --- |
| Diagnostic `16384024881` | 4,977,199 | `13c26a9740d40cf2234d7764dc253ae2f84c98beb321635cc49daa9de5ad050e` |
| Status `16386675080` | 16,685 | `0fa3a69b78002041e013c3d254555e3a6978d4dfc783a67ac455273516f647e1` |

The packet retains all 175 small diagnostic text members and all three status members exactly. The only omitted diagnostic body is the large native donor map `donor-checkpoint.json`; its complete original hash, size, producer header and entry-count summary are preserved. No native binaries, toolchains or signed download URLs are included. `packet-manifest.json` hashes every other retained packet file.

The complete final producer job log is preserved separately (123,114 UTF-8 bytes; SHA256 `d3befea3ecb9ae17703b69a8e2dce1b93602d53c3974b3d4b923cc09177a453b`). The diagnostic ZIP was initially recovered while native packing continued; the final run, job, status artifact and native metadata were subsequently checked. The transport receipt preserves that distinction.

The reviewed read-only receiver functions `inspect_zip` and `verify_guard_coverage` were reused locally with the current V11 source control and artifact bindings. The preserved implementation and explicit validation inputs document this usage. The original V9 reporter entrypoint was not run for V11. Independent review is separate from this receiver's validation report.

## Native progress is separate

GitHub reports native artifact `16386625122`, 3,638,976,409 bytes, SHA256 `ee39d3fb4cc79037e154d9eef61513fdaa6e28b3e18a89a45a0f9e81301f469d`. The authenticated status records inner `checkpoint.tar.gz`, 3,638,976,051 bytes, SHA256 `e03ea792ac50583269a568170bec24f5d6c6139601bc6fa8bb617d62d9fec8c8`; the producer log reports 102,107 files. No native archive was downloaded locally. Any later reuse must verify complete outer and inner bytes, producer/source/marker identity and compiler/configuration compatibility before unchanged common admission.

Source review, native cache admission, current compilation, exhaustive audit reconciliation and mathematical contract acceptance remain separate.
