# Exact V12 identity regularity compiler feedback

This packet preserves diagnostic evidence for proof source `2c4efc30e1ae9765bc23910c353b79ac030068a8`, helper `598cf3b8d506dd5650deeb7a915e4310aa7c6e15`, [run 48512621902](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48512621902), attempt 1, job `149034467693`. The run completed with failure at 09:40:35 UTC on 2026-12-10. It does not validate later source changes.

## Actual result

ReferenceAdoption now compiles successfully. All sixty-four allowed dependency targets and all eleven guarded dependency stages passed, and the complete non-owned import boundary passed. Thirteen owned incremental checks passed, SelectedIdentityAdoption failed, and MovingSelectedAttachment was blocked. All guarded inputs remained stable. Full fresh compilation, exhaustive Audit and the runtime verifier did not run; the action remains Open.

The SelectedIdentityAdoption log reports a line251 finite-energy mismatch between continuationDensity for ofStripData and stripDensity, kernel metavariables in zeroNeckOrdinaryStrip at line225, a line256 frame application with v.map where u₀.map is expected, and line366/379 existential-wrapper mismatches whose printed types appear identical but involve non-exposed embedding/model definitions. The complete failure log is retained at `raw/proof-evidence/logs/owned-14-SelectedIdentityAdoption-build.log` (6,779 bytes; SHA256 `5f8cb7b245503a7130baa160de76de9579039218902877f633a501b4806c1ac8`), together with its exact common-controller receipt. This packet contains no source repair.

## Transport and checks

Both complete small ZIPs were downloaded and authenticated against separately queried GitHub artifact metadata. Every member was read completely with CRC and SHA256 checks after path, type and size validation. All eighty immutable source Git-blob and SHA256 bindings, five configuration bindings and four verifier inputs matched the guarded source. All 177 guard-listed proof bodies and receipts were present and hash-checked. Twenty-five common plan/summary/incremental-log receipts matched their exact source, compiler, roots and result. The outer common-controller logs retain the unchanged `--wfail` invocations. The diagnostic and status guards are byte-identical.

| Artifact | ZIP bytes | SHA256 |
| --- | ---: | --- |
| Diagnostic `16390450305` | 4,979,333 | `78d05bfa69b4d8d31b11b260bf7d437e268c00e0fec684623e355a8e0be95d50` |
| Status `16391096227` | 16,819 | `0548b977928759a78295a946e3833a35214f85ec526e79a3101b3193ecd09e46` |

The packet retains all 181 small diagnostic text members and all three status members exactly. The only omitted diagnostic body is the large native donor map `donor-checkpoint.json`; its complete original hash, size, producer header and entry-count summary are preserved. No native binaries, toolchains or signed download URLs are included. `packet-manifest.json` hashes every other retained packet file.

The complete final producer job log is preserved separately (126,393 UTF-8 bytes; SHA256 `8401c7a9926af1dadcecb72f7a1380fb93be695bf8017a68108c0ae7cffcc421`). After a brief executor outage, the diagnostic ZIP was recovered before the final producer metadata was checked; the final run, job, status artifact and native metadata were then verified. The local ZIP timestamp is after the producer's completion time. The transport receipt preserves the distinction between initial recovery and final producer verification. An unpublished fallback reader draft was prepared, but no new reader workflow was launched.

The reviewed read-only receiver functions `inspect_zip` and `verify_guard_coverage` were reused locally with the current V12 source control and artifact bindings. The preserved implementation and explicit validation inputs document this usage. The original V9 reporter entrypoint was not run for V12. Independent review is separate from this receiver's validation report.

## Native progress is separate

GitHub reports native artifact `16390391379`, 3,639,884,870 bytes, SHA256 `498d64161cbb5002e73b412586329ccffba133044dbb6e929c183220b3b4437d`. The authenticated status records inner `checkpoint.tar.gz`, 3,639,884,512 bytes, SHA256 `a42a09e2e4270d9faee3b6703ab58729d77329414c3bbe9f300dff5b9b78ef74`; the producer log reports 102,115 files. No native archive was downloaded locally. Any later reuse must verify complete outer and inner bytes, producer/source/marker identity and compiler/configuration compatibility before unchanged common admission.

Source review, native cache admission, current compilation, exhaustive audit reconciliation and mathematical contract acceptance remain separate.
