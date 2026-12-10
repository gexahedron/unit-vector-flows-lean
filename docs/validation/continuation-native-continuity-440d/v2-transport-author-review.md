# V2 hosted evidence receiver and bounded log transport

Status: implementation and requested offline tests complete; independent transport review pending. This is not producer evidence, Lean compilation, or mathematical acceptance.

## Exact scope and source binding

The fixed expected root scope is **110 = 9 owned + 57 EquationContinuity + 44 exact added dependencies**. The frozen validation base is `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`. The actual producer plan must independently match this scope before final reception.

The receiver's nine owned modules are Core, Interfaces, Families, Paper, EquationAdapter, RetainedAdapter, PaperAdapter, CoherentAdapter, and Audit in `JainFirst.Unconditional.ContinuationNativeContinuity`. It exports their nine log bodies and six compiler facets each, for 54 facets.

The exact 44 added names come from reviewed dependency-map blob `fa670feae761236250f7d42f1429328ca5de2f98`: 11 ContinuationCoherentCorrections modules at `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f` and 33 ContinuationPhysicalPhase modules at the explicitly selected compatible phase source `22ae26adfe77c13985f3ca9af270aec517201d19`. No added namespace wildcard is accepted. Every allowed added name is mandatory in the source map. The remaining non-owned roots must still satisfy the existing EquationContinuity namespace restriction; total count and disjoint named sets leave exactly 57 such roots.

The source-only test fixture derives from corrected static-map blob `c0a23af577513adbbe11c642b92fae4f3fd3f793`, replaces RetainedAdapter and Audit with the reviewed repaired source hashes, adds CoherentAdapter, and joins the exact 44 map records. It contains no executable producer/run pins. Its repaired own bindings are:

| Module | Git blob | SHA-256 |
| --- | --- | --- |
| RetainedAdapter | `3617e3c39e585b35e7f2e9d61e30ca2b45a852a4` | `770ed82d982bdfcc12be7cbb9e3327f570ce1269a30a163d9485a6c1308020e4` |
| Audit | `966e32d2a22a747ec5b4f4ecb50114cbb088b780` | `497a2ad4d32ae22c07b7c1720f157b10ca4ff64c3e12bebd4eb0376127919809` |
| CoherentAdapter | `81d5e0ca6b2055a73f41a5940fbb37e05960a7c1` | `88f0d2c10bc2c8406b76ea63129eb32f3abfa642b2ab4cba4f7c178ad925c6f8` |

## Published candidate files

All paths are intended below `docs/validation/continuation-native-continuity-440d/`. These were published only as immutable Git blobs and read back byte-for-byte. No branch or workflow was changed. Original V1 files and receipts remain intact.

| Filename | Git blob | Bytes |
| --- | --- | ---: |
| `receive-hosted-checkpoint-v2.py` | `a5ed2e83cc814538c9e3d9228a87deb4ff95a7ff` | 36799 |
| `hosted-log-transport-v2.py` | `d7a86d40fabea51106eb5e2a2e258185df880391` | 17556 |
| `hosted-log-parser-v2.js` | `31897e8907f833f8f077dff9335036132b2f1adb` | 17457 |
| `hosted-v2-source-fixture.json` | `3b91e6daae2908a117176f78eeba26d644587a91` | 45504 |
| `test_receive_hosted_checkpoint_v2.py` | `68b9f7e42dca49480f3085f426589818674ecc37` | 17604 |
| `test_hosted_v2_transport.py` | `8a24f947894f93ee71ae0b8fcfe30607a04387c2` | 4415 |
| `lean-ci-receive-440d-v2.yml` | `058e5cecd2e5a0debef4f179aa8475d1b69a39bd` | 5058 |

Receiver SHA-256: `963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162`.
Helper SHA-256: `167d53db8c35e07b992ba280fab8c05b9a28d4339fc12c9ee9ceba89a8fdece4`.
Parser SHA-256: `b511360f1225fb26c35661449a01e284e5da4f1b0b96f30a11a9caccf7f9c95b`.

## Exact changes

- Receiver: adds CoherentAdapter to OWNED and embeds the exact 44-name ADDED_ROOTS set. Pins, actual plan roots, inherited roots, and complete fresh records must all have 110 entries. The pinned source map must contain all nine owned and all 44 added names; any remaining root must be EquationContinuity. Original exact source-map, identity, provenance, audit-list, compiler command, log/facet digest, and final-success checks are retained. Only the owned-count report changes from eight to nine.
- Helper: opens the versioned receiver and pins its exact SHA-256; asserts 110 complete roots and 9/54 owned outputs; requires Audit plus eight other complete owned logs; reports 110/9; packages the versioned helper filename. All hashing, original metadata, bounded splitting, download margin, archive limits, and emitter logic are unchanged.
- Parser: independently requires the receiving-job anchor to state 110 roots and nine owned modules. Its selftest now rejects the old65 count and owned8 count separately. Framing, payload/text/archive digests, consumer/job binding, sequence checks, and bounded joins are unchanged.
- Receiver tests: preserve the nine original test methods and all prior malformed/archive/range/progress cases, adapting the source fixture and assertions to 110/9/54. Two new malformed cases reject old65 pins and a 110-entry map that removes one exact added module and substitutes an unreviewed same-namespace name.
- Consumer template: references only versioned receiver/helper/pins paths and the exact new receiver/helper hashes; uses an isolated v2 branch guard, workflow name/path, concurrency group, and artifact name. It remains a documentation template. The remote consumer has not been created or launched.
- One source-bound synthetic roundtrip test exercises actual receiver reception, helper prepare/emit, and Node parser together. It compares the resulting archive bytes and original metadata bodies without accepting those synthetic receipts as compilation.

The complete unified diff for the five adapted original files is blob `aa761b306528072aaf22aca66d8c1bb3e4f25801`, SHA-256 `cb449cd64517b8e842d2071779d6a4d6fb8a2e3dcba950740a5f1de7aa950027`. New fixture and roundtrip files are separately pinned above.

The existing JSON and wire schema strings remain unchanged because the record structures and framing have not changed. Versioned filenames, source hashes, and strict scope anchors distinguish V2. Old 65-root source pins and old 65/8 transport anchors are rejected.

## Executed validation

Runtime: Python 3.12.16 and Node v24.22.3 with `/bin/bash`, login disabled. All checks actually executed in the lightweight executor; no Lean build ran.

| Check | Observed result |
| --- | --- |
| Adapted receiver suite | All nine methods PASS, including 17 malformed-archive/scope cases and unchanged range tests |
| Actual helper selftest | PASS: generator/emitter, Unicode/CRLF, binary read boundary, and hashes |
| Actual parser selftest | PASS: split payload, seven malformed transport cases, two foreign-consumer cases, five malformed-base64 cases, three SHA vectors, UTF-8 vector |
| Actual receiver/helper/parser roundtrip | PASS: 110 roots, nine owned logs, 54 facets, original metadata bytes preserved |

The executed-test receipt, with complete original output strings and SHA-256 hashes, is blob `28190b01c2f0261e31f167ab67e608c90a5827da`, SHA-256 `75f23a03479504ec09bea68bd77ca03bee31316db7dd90c36f0bdd1811183900`. Local executed file hashes match every candidate file hash listed above.

A first combined file-write command was rejected before process creation because the argument was too large. It performed no write or test. Bounded file writes then succeeded, and every recorded validation command returned zero.

## Reception boundaries and next inputs

Final reception must still bind actual completed-success run metadata, exact artifact provider metadata/digest/size, integration/source/tree/workflow identities, full checkpoint inventory, actual 110-root plan, all 110 fresh successful compiler receipts, and the unmodified original metadata bodies. The receiver verifies every inventoried body, including discarded dependency cache/output bodies; it does not turn a subset export into a subset gate.

Limits remain: provider ZIP at most 8 GiB, default selected output budget 256 MiB, log-transport archive at most 16 MiB, at most 32 parts, and 2,490,000 weighted bytes per emitted part. All final acceptance and 26-head audit semantics remain independent review obligations. This transport adaptation neither omits nor interprets the original Audit output.

No actual producer archive has been received by these tests. No peer branch, primary ref, active consumer, or source proof was modified.
