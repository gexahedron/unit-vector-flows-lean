# Independent hosted evidence transport review

Reviewed on 2026-12-10 (UTC). This review concerns the owned evidence transport and static validation identities. It does not accept any mathematical result or completed producer build. No producer artifact has been received in this review.

## Reviewed identities

| Item | Immutable Git blob | SHA-256 | UTF-8 bytes |
|---|---|---|---:|
| Python transport helper | `696a257a512a34e69b1c019c9d440ba4dfbc7f30` | `02ecdf627d0781c366a6d335dfbfbee4def4fc945b11e3415b2eb8740cd4523e` | 17,533 |
| Read-only workflow template | `b165b48a8bf7f99ce90cd0b4c73bdbb4f41ce790` | `ea99b3287562dd427f2513398ed33588bbfc04070621e80dbc7743630a70ffdf` | 4,995 |
| Seeded static input candidate | `a149753c6dabfa8c36298f2576d915b92b264beb` | `3bbf2f8a655910675d95266cbb5c079e92f30f2493fc89c5ed449aa41475352a` | 26,965 |
| Repaired cloud log parser | `14b880f6781a09bb2ed04b3884088e110b44f630` | `b38c7f454d1f73499ead6abebf94a5aa034fd4cdfe79861f2e69807d9ce3696d` | 17,246 |

All four byte strings were fetched from their immutable Git blobs and independently hashed in the cloud JavaScript runtime.

## Python helper and workflow: source review

The helper pins the already reviewed receiver at SHA-256 `6650a7173ae8ba6602030ad5fb9b0eb9a03d5d9060805749783ca1ab8a444572`. Its preparation path requires the original producer reports to describe all 65 fresh roots passing, with all eight owned roots complete, eight owned logs, and 48 owned output facets. It retains the complete original plan, summary, strict-result and inherited-input reports. Its archive contains only the receiver-selected owned output bodies and metadata. It does not export dependency binary bodies or the raw producer ZIP.

Text is read with newline preservation and emitted as indexed ASCII JSON string segments; the complete Audit text is first. Binary archive segments, each part, and the whole payload carry byte counts and SHA-256 digests. Actual weighted output size determines the number of jobs, capped at 32 parts. The observed 3,250,278-byte connector response is empirical evidence, not a documented connector limit; incomplete frames or mismatched hashes must remain failures.

The workflow template uses the exact owned branch and same-repository condition, sparse checkout of the reviewed receiver/helper/pins paths, read-only contents/actions permissions, and a token scoped to the download step. It installs no Lean toolchain and changes no producer source or common gate. Remaining jobs run sequentially, verify the helper's immutable Git-blob identity, and emit only the actual remaining parts.

The helper's Python selftest is prepared but has not been executed while the local workspace is unavailable. The reviewed fixture calls the actual `protocol`, `split_payload`, and `emit` functions, capturing both text writes and `stdout.buffer`. Its text includes non-BMP Unicode, CRLF, quotes, a backslash and a tab. Its 65,797 binary bytes cross the 48 KiB read boundary and require final base64 padding. It verifies every emitted part descriptor and digest, the complete payload digest, original text and binary roundtrips, header hashes, segment continuity and final segment counts. It also requires rejection after changing a part.

The new helper differs from predecessor blob `ca8f20493130b2d87a97f1f3cc1760f7744a9df7` only inside `selftest`: the complete source prefix and suffix surrounding that function were compared and are identical. The new workflow differs from predecessor blob `0a8c8ad9b685087a630eb5c37208f2f2b722b815` only in its two helper Git-blob pins. The new helper/workflow identities in the table supersede those predecessors for eventual launch.

This is a source review, not an executed Python test result. The actual controller must pass its selftest before downloading the producer artifact. At this review, the controller remains an unpublished template; completed producer metadata and final artifact pins are still required before launch.

## Seeded static identities

The new candidate was compared with the original static file at commit `5dff3e19ede31551213a43c60069d2d4d886d92f`. Both complete 65-entry source maps, all Git-blob/source-SHA pairings, and the compiler/configuration identity are unchanged. There are zero internal source-map mismatches. Only the intended seeded run/head/integration/tree fields, expected workflow identity, and explanatory purpose changed.

The owned source commit `d66911d240fa17ae910f449fdb7a54b0c1396c82` and source-union commit `400b278e117ad0536615737c1e2e3cf2d386ec48` remain pinned. The seeded candidate expects head `78b21a389840ad4d3e9432e2c457326308dbb451`, integration `9e637780683e2703976fe577693334f62679276a`, integration tree `5ecb7be8a4773763f6e13338d81cbb8ee4f3b37f`, and run `48433059255`, attempt `1`.

This is a static candidate, not a runnable final pin set: completed provider/artifact metadata and actual workflow identity still need verification.

## Cloud parser: executed tests and supersession

The earlier parser blob `7afea5d33cd4870330a71cae0229613be5d94cf9` is superseded. Independent execution found that its grouped base64 regular expression overflowed the JavaScript stack on a valid 8 MiB encoded string. The repaired parser uses linear alphabet/padding validation with canonical padding-bit checks and preallocated UTF-8 output arrays.

The repaired source requires an independently pinned consumer repository/run/attempt/integration, unique job IDs, part zero from the pinned receiving job, and exactly one matching `TRANSPORT_READY` marker from that job. It verifies every part's framing, sequence, byte count, weighted size and digest; the complete payload digest; every reconstructed text's original byte count and digest; and the complete binary archive digest.

Independent cloud execution passed the Unicode/CRLF text-and-binary two-part fixture, five malformed transport cases, two foreign-consumer cases, five malformed base64 cases, three standard SHA-256 vectors and the UTF-8 vector. A maximum supported archive test decoded 22,369,624 base64 characters to exactly 16,777,216 bytes and checked every output byte. Seven further malformed alphabet/padding cases and three unpaired-surrogate cases were rejected; an 8 MiB ASCII UTF-8 conversion also passed.

These results qualify the transport tooling. Actual acceptance still requires the completed producer's exact checkout and 65-root receipts, source/import provenance, the eight owned outputs, and semantic review of the elaborated 23 API types, 13 complete contract bodies, and recursive actual-origin Std3 audit.
