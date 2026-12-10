# Independent V2 evidence-transport review

Status: **source and executed-test-receipt review PASS**.
This concerns evidence transport only. Actual producer evidence has not been
received or accepted by this review; Lean compilation and the original
mathematical action remain separate acceptance gates.

## Exact reviewed candidates

| File | Git blob | SHA-256 |
| --- | --- | --- |
| receive-hosted-checkpoint-v2.py | `a5ed2e83cc814538c9e3d9228a87deb4ff95a7ff` | `963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162` |
| hosted-log-transport-v2.py | `d7a86d40fabea51106eb5e2a2e258185df880391` | `167d53db8c35e07b992ba280fab8c05b9a28d4339fc12c9ee9ceba89a8fdece4` |
| hosted-log-parser-v2.js | `31897e8907f833f8f077dff9335036132b2f1adb` | `b511360f1225fb26c35661449a01e284e5da4f1b0b96f30a11a9caccf7f9c95b` |
| lean-ci-receive-440d-v2.yml | `058e5cecd2e5a0debef4f179aa8475d1b69a39bd` | `f8f29a5588636b94bc46a02e0ac42cc60f4f193813b66f5e98a0e3a9965f0940` |
| hosted-v2-source-fixture.json | `3b91e6daae2908a117176f78eeba26d644587a91` | `d5ae339f31938071d171cf26f6853239e345aa37cc47ccf6d3a6f51b03e1e6fe` |
| test_receive_hosted_checkpoint_v2.py | `68b9f7e42dca49480f3085f426589818674ecc37` | `874b295203b6871a462662174023309ed7932b0e765489d9c0f529e500957cba` |
| test_hosted_v2_transport.py | `8a24f947894f93ee71ae0b8fcfe30607a04387c2` | `e7623880df7663a1b8c39b01df1d45591e9e6a589c5092995e705d44880c2ed1` |

Every listed file body was independently retrieved and hashed.
All lengths and hashes agree with the complete original execution receipt
`28190b01c2f0261e31f167ab67e608c90a5827da`
(7106 bytes; SHA-256
`75f23a03479504ec09bea68bd77ca03bee31316db7dd90c36f0bdd1811183900`).

## Scope changes and unchanged safeguards

Complete line comparisons were independently computed against the previously
reviewed V1 receiver6650a717, helper696a257a, parser14b880f6 and templateb165b48a.
The production changes are confined to the exact110-root /9-owned /
54-facet scope, new versioned filenames and pinned hashes, and the named
44-module dependency set.

The receiver's embedded ADDED_ROOTS set contains exactly the44 module names
from independently reviewed mapfa670fea. All are mandatory, and all nine
owned names are mandatory. The remaining57 names must have the original
EquationContinuity namespace. The actual plan, source map, inherited-root
scope and complete fresh result set must equal the independently supplied
pins; their reported size alone is insufficient.

The fixture's complete source_sha256 and source_bindings maps were compared
to actual frozen-validation static blob
`4ffb5b7158bb6193140fd4c9f8858c85f2b54b95`.
Both maps are exactly equal, including the repaired RetainedAdapter, expanded
Audit and new CoherentAdapter. Those110 source bodies were separately
rehashed against actual integrationb195c543 in the independent source/control
review. The fixture supplies test sources only; it is not a final producer pin set.

All prior receiver safeguards are unchanged: raw provider metadata hashes,
exact run/head/integration/workflow identity, provider artifact digest and
size, complete outer ZIP digest, per-block binding of later range reads to
that same verified ZIP, bounded archive parsing, inventory and body hashes,
safe names and link/PAX handling, complete original metadata preservation,
and atomic no-replace publication.

Final mode still requires provider-reported workflow success, all110 unique
successful strict compiler records, exact source/compiler bindings, stable
inputs, complete six-facet output records, and the original owned Audit list.
It exports only the nine owned logs and54 owned facets, together with the
unmodified complete plan, summary, strict-results, strict-inherited and
provider/pin/report metadata. Every inventoried archive body is verified,
including bodies that are discarded rather than exported.

The helper still pins the receiver source before invoking it and requires a
complete final reception before packaging. It transports the complete Audit
first, all eight other owned logs, all original metadata texts and the
complete filtered archive. The framing, byte counts, SHA-256 checks,
16MiB archive limit,32-part cap and2490000 weighted-byte part budget are
unchanged.

The parser retains the independently pinned consumer identity and receiving
job ID, unique TRANSPORT_READY anchor, unique part/job identities, sequence,
length, per-part/full-payload hashes, complete file hashes and archive hash.
Its production scope anchor is now110/9. The legacy65/8 anchors are rejected.
Record/wire schema strings remain unchanged because record structures have
not changed; explicit versioned sources and exact scope checks distinguish V2.

## Consumer template

The template remains a documentation candidate. It points exclusively to
the V2 receiver/helper/pins paths and their exact reviewed hashes. Its same-
repository branch guard is the isolated V2 consumer branch. Permissions
remain contents:read/actions:read, credentials are not persisted, and the
token is supplied only to the authenticated download step.

The first receiving job emits part0. Additional jobs run only for actual
remaining parts, with max-parallel1, an attempt-specific owned-only artifact
handoff and verification of the helper blob before emission. There is no
Lean installation, source modification, contents-write permission or producer
mutation. No active consumer workflow or final producer pins are supplied
by this review.

## Executed checks and original receipt integrity

All four complete output strings in receipt28190b01 were independently
rehashed; their byte counts and SHA-256 values match the receipt exactly.
All recorded exit codes are zero. The candidate files' independently
computed hashes match the recorded executed-file hashes.

| Recorded check | Result and inspected coverage |
| --- | --- |
| Receiver unit suite | Nine methods passed. All prior archive/range/progress safeguards remain;17 malformed archive/scope cases include old65 pins and substitution of one mandatory added name by an unreviewed same-namespace name. |
| Helper selftest | Actual generator/emitter, Unicode/CRLF, binary read boundary and hashes passed. |
| Parser selftest | Split payload, seven malformed transports, two foreign-consumer cases, five malformed base64 cases, three SHA vectors and UTF-8 vector passed. |
| Actual synthetic roundtrip | Receiver receive, helper prepare/emit and Node parser passed together. It checks110 original receipts, nine exact owned logs,54 facets, archive-byte equality, and unchanged original metadata text/archive bodies. |

The adapted nine-method suite was compared in full with the original suite.
Its changed fixture and assertions use110/9/54; no prior safety test was
removed. The separate roundtrip source was read in full. It invokes the
actual implementations and checks both textual and archived original bodies.

These recorded executions used Python3.12.16 and Node24.22.3. The receipt
preserves the initial oversized write-command rejection as a preparation
failure before any process or test ran, followed by the bounded successful
writes and actual test executions. Synthetic compiler receipts remain
synthetic inputs throughout the report.

## Actual-use boundary

Before final reception, independently bind the actual completed producer,
attempt, artifact provider bytes/digest/size, integration and workflow SHA,
frozen baseline, full110-root plan, fresh setting, compiler/configuration
identity and complete original receipts. The receiver's source-level
checks do not replace those independent input-pin checks.

After reception, independently review the actual elaborated26 public types,
13 complete contract bodies and recursive8-origin Std3 audit, together with
the actual compiler-import/source provenance. This transport review neither
interprets the mathematical audit nor closes the original action.

No actual producer archive was downloaded and no branch/ref, active workflow,
peer proof source or evidence status was changed by this review.
