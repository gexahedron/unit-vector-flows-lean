# Separate source-only evidence reception: author delta and execution review

Status: prepared immutable tooling; synthetic execution passed; actual producer evidence has not been received. No branch, ref, PR, workflow, source manifest, Lean source, or action status was changed by this preparation.

## Exact scope

The new copies admit only the independently selected strings `equation57` and `coherent12`. Their complete module-name sets are literal data in the receiver and root verifier. The helper and parser carry only the corresponding fixed counts, and the receiver/root verifier bind those counts back to exact names. Arbitrary counts, namespace-prefix matches, same-count module replacements, and the historical native65/native110 plans are refused.

| Preset | Action | Existing audit root | Planned and retained roots | Logs | Six-facet bodies |
| --- | --- | --- | ---: | ---: | ---: |
| equation57 | continuation-maps--breaking-equation-continuity | JainFirst.Unconditional.ContinuationEquationContinuity.Audit | 57 | 57 | 342 |
| coherent12 | continuation-maps--breaking-coherent-corrections | JainFirst.Unconditional.ContinuationCoherentCorrections.CoreAudit440d | 12 | 12 | 72 |

Equation names/action/audit are bound to contribution manifest Git `34637f8f0330fb13d619571428a6630fedc696eb`. The actual source-only candidate source map is `8f47870f6ade6518df1b1848d4e51062403c8836`; the57 implementation/Audit body identities are unchanged from source `ce64be11f681e2d7f4a14d503af8c8fc723df174`.

Coherent names/action/audit are bound to manifest `c4a69d28603ee89536dc94e66e75c0429e663cfc`. The11 implementation bodies are the reviewed source subset at `534daa4cb0c2d53408b2973c7d3ee602b949f187`. The additional audit is `4be1cbfde0204b80fde00ea302c44fd39edf2c9b`, SHA256 `b5a0fcc747e743922ea940e52b8e9d84e3156fab45b4465137478d7153d6d0c6`. Final `owned_source_commit` must identify the actual source-only candidate containing this audit, rather than incorrectly claiming the11-file source commit already contains it.

The source-binding fixture is explicitly synthetic. Its real byte/Git maps are copied from the reviewed Equation inputs and static-v9 at `206143bd1b3f29489196de7ed6fd1befb40ff8f9`, plus the exact CoreAudit above. Its rejected native110 map is used only for a negative scope test. It supplies no actual completed producer identity or fresh compiler evidence.

## Candidate files

All candidates below were created as immutable Git blobs and read back byte-for-byte. Their intended documentation directory is `docs/validation/continuation-source-evidence-440d/`. Pako is an unchanged existing vendor blob, not a new vendor source.

| File | UTF-8 bytes | Git blob | SHA256 |
| --- | ---: | --- | --- |
| receive-source-checkpoint-440d.py | 39833 | `4558461c149b15609297e9144af930476c33e9e0` | `7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95` |
| source-only-receiver-fixtures-440d.json | 35439 | `5d9414cec33111aad2f5e2f29f8c676444d27991` | `40802421dc5b2353265bf670a5e19539bd8794c5fda55dbcd6bd648f580e2c63` |
| hosted-source-parser-440d.js | 18353 | `ffa1726d9a2c4fb05658b741bac0b1d38eba098d` | `e5712c9efc5c2f9630c1c062ca456deac5a0c254dd2670c07b603500a54bac7b` |
| hosted-source-transport-440d.py | 18348 | `10d4ffde45ffb7173161cfac04ecf8aba22aed97` | `414560ee6693091e0a02329e7ad11e88c8fc6d5c8e3352ab2b588405349a16dc` |
| lean-ci-source-receive-440d.yml | 5048 | `ade1b83438eb16b0494481e5a6749bd66181343a` | `0a8ad76705120f5370afba7816d0d0e27884c6e0fd42441211bfe6830aac4cd0` |
| root-source-archive-440d.js | 37761 | `244ea3928e9375afb65c1f3e66d190092cfebf82` | `cfcd81c4c7b7bae432242e84c040440714765daf989cf811a759e5c35516abe6` |
| pako_inflate.min.js | 46859 | `2535eafcc30cfc6bf138e8861723cdb8fd491a80` | `ede2693a4a6a5126b9d35669062b358ecab6ae7b9b86a1cf302feb45a8514907` |
| test_receive_source_checkpoint_440d.py | 19310 | `4ffbab87dc36c84daf00269a1b395585e4cd334f` | `1b5fe73b10a4fac37a74459ff3db2109a14a79edfb3bff80fcf3d0adad890dba` |
| test_hosted_source_transport_440d.py | 7124 | `deab238fef1ac2cc1dd14385bf1140476528319f` | `9ad41e42768305264cba3b8ef567c88d8c2af35f8d121fc360be15c1360c8bd3` |
| test_source_archive_440d.js | 4811 | `3f8c44ecd3bb501a2716357c13e6719186f0cb0c` | `5f6718e72e2ac1ad51c921c5a4d29a48ba79baa94d655edc1f865302dacdfcb8` |

The inert YAML is saved as documentation. Its eventual active path, only after successful producer pins and independent review, is `.github/workflows/continuation-source-evidence-receive-440d.yml`. It is guarded to the same-repository PR branch `codex/continuation-source-evidence-receive-440d`. Its input directory is `docs/validation/continuation-source-evidence-440d/source-reception/`.

## Exact original bindings and delta

| Candidate component | Reviewed original Git blob | Reviewed original SHA256 |
| --- | --- | --- |
| hosted-source-parser-440d.js | `31897e8907f833f8f077dff9335036132b2f1adb` | `b511360f1225fb26c35661449a01e284e5da4f1b0b96f30a11a9caccf7f9c95b` |
| hosted-source-transport-440d.py | `d7a86d40fabea51106eb5e2a2e258185df880391` | `167d53db8c35e07b992ba280fab8c05b9a28d4339fc12c9ee9ceba89a8fdece4` |
| lean-ci-source-receive-440d.yml | `058e5cecd2e5a0debef4f179aa8475d1b69a39bd` | `f8f29a5588636b94bc46a02e0ac42cc60f4f193813b66f5e98a0e3a9965f0940` |
| receive-source-checkpoint-440d.py | `a5ed2e83cc814538c9e3d9228a87deb4ff95a7ff` | `963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162` |
| root-source-archive-440d.js | `3bdeb624d3899d7b7b8160b338dcf51da5a72dbf` | `8896137a42adbc50663bdd15b89451ab1ec186e9e855f3308c8b220b614e439c` |

The complete five-component unified diff is Git `fef1b27eba2873df644a5a87242384f47477ee94`,71,072 bytes, SHA256 `47818a9b40448c713900dfc1558c5142442c5e48a7a8a96765ea5af49e72e73a`. It was generated from the exact original and candidate bytes, with both Git identities recomputed locally, and the complete uploaded diff was read back unchanged. The original native files are preserved.

1. Receiver: replace native action/owned9/added44 constants with two closed literal presets. Require the complete source-map key set to equal the selected preset. Bind plan action/audit/roots, complete record/inherited counts and exports to that preset, and record `scope_preset` in the generated receiver report. Every planned log and all six facets are selected. Provider hashes, success/run/head identity, whole-ZIP digest and range revalidation, safe complete tar/gzip inventory, complete original metadata, compiler/source/log/output bindings, flags, stable-input checks, no-replace commit, URL redaction and cleanup are unchanged.
2. Helper: pin the new receiver SHA and path; use its literal scope/count/audit to retain all selected texts. Add scope to the generated manifest, transport report, receiving-job anchor and part-common frame. Standalone part emission validates the closed preset/count pair without needing a receiver copy. The original selftest runs once for each fixed preset. Download, complete receiver invocation, deterministic PAX/gzip bytes, complete selected-file hash checks and splitting algorithms are unchanged.
3. Parser: require independently supplied `expected.scope_preset`, bind every common frame and the receiving-job anchor to it, and return the scope with the original recovered bytes. Existing part/line/hash/consumer/job identity and complete text/binary verification are unchanged. Its selftests cover both fixed presets and foreign/missing scope inputs.
4. Root archive verifier: add the exact same two literal name sets, bind expected/recovered/pins/manifest/report scope, and require the corresponding complete text/export/manifest/member inventories. The regular-member count is exactly `7*N+11`:410 or95, with PAX count at most that count and total headers at most twice that count. This does not permit a caller to enlarge the inventory: expected paths are constructed only from the literal preset, and all set equalities are checked before inflation. Gzip integrity/completion/single-member checks, enforceable64KiB streamed inflation, canonical PAX/tar rules, per-body SHA, original checkpoint/metadata/receipt joins and lossless JSON parsing are unchanged. The root export is named `SourceOwnedArchive` to keep the native copy distinct.
5. Template: change only isolated source-only paths/names/branch/artifact labels and exact receiver/helper hash pins. Checkout/setup steps,30/10-minute timeouts, read-only permissions, no persisted checkout credentials, transfer/splitting guards, artifact retention and matrix bound are unchanged.

The transport protocol schema and marker prefix remain the reviewed versions. Scope is an additional binding, not a new arbitrary-scope protocol or acceptance policy.

## Counts and limits

| Inventory | Equation57 | Coherent12 |
| --- | ---: | ---: |
| Receiver exported files, excluding generated receiver report | 408 | 93 |
| Consumer manifest file map | 409 | 94 |
| Regular selected tar members, including report and manifest | 410 | 95 |
| Separately transported text files | 66 | 21 |

The six facets remain `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, and `.ir.sig`. All original metadata remains present and byte-bound; unknown, unselected dependency binary bodies are still fully verified as members of the original producer checkpoint but not re-exported.

All original resource limits remain: outer ZIP8GiB, complete checkpoint inflation64GiB, member4GiB, metadata/log64MiB, selected output256MiB, selected compressed archive16MiB, at most32 bounded parts, weighted part body2,490,000 bytes, and root parser job text4MiB. Real Equation342-facet size is not known from these tests. Any actual over-limit archive fails closed; resolving it requires a concrete size/resource review, never omitted logs/facets or an automatic limit increase.

The current local free space is insufficient for a full approximately3.7GB producer ZIP. This task downloaded none. The prepared hosted template checks its own available disk margin before download. The unchanged receiver also retains its strict HTTP206 full-digest/range mode, if a separately verified usable URL and final pins become available.

## Actual executed tests

Full receipt Git `2e78f6a4308b27a3cffe94023d69d7f722963613`,13,637 bytes, SHA256 `5374bce63c8fb96c9523b53f3dd8ba447c72a98eb63642625f11e57bee0158d4`, includes complete original combined stdout/stderr for all four executed commands, individual log blob/hash/length bindings, all input file pins, exact exit codes and elapsed tool wall times.

Environment: Python3.12.16, Node v24.22.3, explicit `/bin/bash` with login disabled, working directory `/tmp/source-evidence-440d`. No Lean/Lake, network download, producer run, or consumer workflow was used by the tests.

- `python3 -m unittest -v test_receive_source_checkpoint_440d.py`: all9 retained methods passed. The positive path compares every original selected body under both presets. The malformed-input loop exercises22 archive/provenance/scope cases per preset, including exact-name replacement, missing root, old65/native110 and missing/foreign preset. Existing range revalidation, signed-URL redaction, ZIP64, duplicate JSON/path, no-replace and progress-only checks are retained. Progress-only synthetic output honestly retains its two available roots and never claims final success.
- `python3 hosted-source-transport-440d.py selftest`: both presets passed the actual generator/emitter with Unicode, CRLF, binary read/split boundaries, original hashes and changed-part rejection.
- `node hosted-source-parser-440d.js --selftest`: both presets passed two-part reconstruction,7 malformed transport cases,5 foreign-consumer/scope cases,5 malformed Base64 cases and original SHA/UTF-8 vectors.
- `python3 test_hosted_source_transport_440d.py`: both presets passed actual receiver -> helper prepare/emit -> parser -> pinned-Pako root archive verification, with original GitHub-style timestamp framing in the synthetic transported logs. All57 records/57 logs/342 facets and all12 records/12 logs/72 facets were retained. The root verifier checked410/95 regular tar members and379/71 actual PAX headers. Every selected body and original checkpoint/control metadata byte was compared with its original synthetic fixture. Fifteen root negatives per preset include changed/missing/duplicate final facets, trailing gzip bytes, same-count foreign modules, cross-scope metadata, missing logs and duplicate JSON keys. Original UInt64 decimal tokens remain exact strings with path/token records.

There was no failed test execution in this candidate sequence. A preparation-only exact textual replacement initially expected9 template helper-path occurrences; the actual original contained8, and that assertion stopped before any candidate was saved. The corrected exact-count substitution produced the unchanged reviewed candidates above.

The independently reviewed Pako source is the original official2.1.0 vendor blob above, with its previously preserved MIT license files unchanged. This task adds no compression implementation or new vendor license.

## Final reception handoff and observation limits

The prepared input directory must contain exactly the reviewer-supplied `pins.json`, raw `artifact-provider.json`, and raw `workflow-run.json`. Existing pin fields remain:
`schema`, `repository`, `artifact_id`, `run_id`, `run_attempt`, `head_sha`, `integration_commit`, `workflow_sha`, `owned_source_commit`, `validation_tree`, `integration_tree`, `source_sha256`, `identity`, `outer_zip_sha256`, `outer_zip_bytes`, `artifact_metadata_sha256`, and `run_metadata_sha256`; this copy additionally requires the exact `scope_preset`.

Those are actual final producer pins. No synthetic fixture identities may be copied into them. The full plan must actually equal the selected preset and report a complete fresh pass. The normal source-only workflow is the standard producer plus the reviewed checkpoint-seed step; it does not print the native validation controller's `JAIN440D_PRODUCER_IDENTITY` marker. These tools do not require or parse that marker.

Provider run/jobs metadata supplies run/head/attempt/path and statuses, but no actual `workflow_sha` field. Actual checkout/plan/checkpoint evidence must bind the integration commit; original `checkpoint.json.producer.GITHUB_WORKFLOW_SHA` must supply the actual workflow identity and be corroborated against the reviewed controller commit. The source-defined checkpoint producer object records both `GITHUB_SHA` and `GITHUB_WORKFLOW_SHA`; this receiver compares them with reviewed pins. If no independent observation of the actual workflow SHA is available before consumer activation, that pin remains unresolved: do not infer it from the run head or invent a marker. The download helper validates final pins before fetching, so a missing observed workflow pin must be resolved before using this prepared consumer.

For an actual hosted consumer, independently collect the actual four-field consumer object (`GITHUB_REPOSITORY`, `GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`, `GITHUB_SHA`) plus its receiving job ID. Call `parseHostedEvidenceLogs(logs,{consumer,receive_job_id,scope_preset})`, then `SourceOwnedArchive.makeVerifier(pinnedPakoSource)(recovered,{consumer,receive_job_id,scope_preset,pins_json})`. Use the unchanged `parseLosslessJson(originalAuditJsonText)` API for semantic audit joins; `number_tokens` has arrays of string/number path segments and exact decimal token strings. Preserve original audit lines/text and the original binary archive. Do not fabricate a GitHub consumer identity for a local direct-receiver path.

All source-only proof/contract/audit acceptance remains with the existing repository review process. These candidates prove transport completeness and original receipt joins when run with actual evidence; they do not accept the Equation action, full coherent producer, native action, or any cache source provenance by themselves. The original actions remain Open.
