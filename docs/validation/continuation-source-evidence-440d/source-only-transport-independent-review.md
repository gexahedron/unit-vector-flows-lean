# Independent review: source-only evidence transport components

Recorded 2026-12-10 07:48 UTC. Repository: gexahedron/unit-vector-flows-lean. Result: PASS for the bounded source adaptation and the specifically recorded V8 parser checks below. Full author archive-suite execution and actual producer reception are separate evidence.

## Immutable reviewed components

| Component | Candidate Git blob | UTF-8 bytes | SHA256 |
| --- | --- | ---: | --- |
| Python transport helper | 10d4ffde45ffb7173161cfac04ecf8aba22aed97 | 18348 | 414560ee6693091e0a02329e7ad11e88c8fc6d5c8e3352ab2b588405349a16dc |
| Hosted-log parser | ffa1726d9a2c4fb05658b741bac0b1d38eba098d | 18353 | e5712c9efc5c2f9630c1c062ca456deac5a0c254dd2670c07b603500a54bac7b |
| Root archive verifier | 244ea3928e9375afb65c1f3e66d190092cfebf82 | 37761 | cfcd81c4c7b7bae432242e84c040440714765daf989cf811a759e5c35516abe6 |
| Inert consumer workflow template | ade1b83438eb16b0494481e5a6749bd66181343a | 5048 | 0a8ad76705120f5370afba7816d0d0e27884c6e0fd42441211bfe6830aac4cd0 |

The corresponding native baselines were independently fetched: helper d7a86d40fabea51106eb5e2a2e258185df880391, parser 31897e8907f833f8f077dff9335036132b2f1adb, root verifier 3bdeb624d3899d7b7b8160b338dcf51da5a72dbf, template 058e5cecd2e5a0debef4f179aa8475d1b69a39bd. Complete line deltas were examined for all four pairs. No baseline object or branch/ref was modified.

The separately copied Python receiver is 4558461c149b15609297e9144af930476c33e9e0, SHA256 7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95. Its independent review d0d5f49c172ffc180ed54a3aa2e215eaab22bd86 verifies exact preset roots and all source fixture pins against manifest 34637f8f0330fb13d619571428a6630fedc696eb and manifest c4a69d28603ee89536dc94e66e75c0429e663cfc, Equation source-inputs 8f47870f6ade6518df1b1848d4e51062403c8836, and static-v9 26452983efd3d475c43ca2f9964cf03dc2d2c648 plus CoreAudit440d 4be1cbfde0204b80fde00ea302c44fd39edf2c9b.

## Scope is joined throughout

The helper loads and hashes the exact source-only receiver, obtains the root set from its closed preset, and still invokes final mode. It requires every 57/12 root, log and all six facets; it packages the same complete selected evidence with unchanged deterministic tar/gzip behavior. Both its consumer manifest and multipart transport report carry scope_preset. Its ready marker and every begin/end frame carry that same preset. checked_part admits only equation57 or coherent12 and matches both count fields to its literal count table. The audit log is selected from the preset, while every other root log is retained.

The hosted-log parser requires an independently supplied supported preset and joins it to the common frames and the receiving job's unique ready marker. The preset determines the required 57/12 counts, rather than accepting a count from producer text. Existing receiving-job, consumer identity, complete part-sequence, payload/text/archive digest and size checks remain. Original text is reconstructed as text, so numeric fingerprint tokens inside audit log lines are not parsed through JavaScript Number during transport.

The root verifier requires expected.scope_preset and matches it separately against recovered parser output, the exact independently pinned pins.json bytes, consumer manifest and receiver report. Its own literal root arrays, actions and singleton audit names were independently parsed and compared to the two fetched manifests: both match exactly, with no duplicate or extra root. The corresponding caller source-hash keys must equal these fixed arrays. It does not rely only on receiver-reported counts or an arbitrary namespace prefix.

## Complete archive and original receipt joins remain

For N=57 or N=12, the receiver's selected-member set is exactly 7N+9: all N logs, all six facets for every root, the four original run metadata files, checkpoint.json/checkpoint.sha256, provider artifact/run documents, and expected pins. The root verifier requires exact path-set equality with this constructed inventory. Adding receiver-report.json and consumer-manifest.json yields exactly 7N+11 regular archived members: 410 for Equation57 and 95 for Coherent12.

The new tar header and PAX bounds derive only from that already-validated expected inventory. They are at most 820/410 for Equation57 and 190/95 for Coherent12, respectively. TarReader still requires exact sorted member order, unique regular paths, matching manifest size/hash, canonical headers/PAX, original body SHA256, exact complete ending/padding, and full expected membership. A supplied inventory cannot expand these bounds because exact preset-name equality and exact selected-path equality are checked before TarReader construction.

All original selected bodies, including binary facets, are reverified at the root against the filtered archive. Its captured original checkpoint inventory then joins every retained run metadata/log/facet hash to the original archive membership record. Provider raw-byte hashes, exact producer run/attempt/head/workflow/integration identity, provider success, original plan and source map, strict source/compiler receipts, log hashes, all six output hashes, complete roots, and stable inherited inputs remain required. No unchanged original receipt or membership check was removed in the complete diff.

The byte/part/path/JSON/decompression limits remain unchanged: in particular the 16 MiB compressed selected archive, 256 MiB selected output, 64 MiB metadata, 1 MiB consumer manifest, 4096-byte PAX record, 32 transport parts, 2,490,000 weighted bytes per part, and 65536-byte inflater output chunks. The pinned unmodified pako vendor SHA256 remains ede2693a4a6a5126b9d35669062b358ecab6ae7b9b86a1cf302feb45a8514907. There is no archive-size relaxation hidden in the scope adaptation.

## Workflow isolation

The template changes names, file locations, consumer branch guard, and pinned copied component identities. It retains same-repository head validation, read-only contents/actions permissions, non-cancelling concurrency, sparse checkout without persisted credentials, unchanged job timeouts, serial multipart emission, one-day selected-text artifact retention and the existing part limits. The receiver SHA and helper Git blob pins match the independently fetched candidate bytes. Inputs are first validated in final mode; the download remains an authenticated GET for the independently pinned artifact id in the fixed repository. The raw producer ZIP is removed after complete receiver verification and is not part of the selected transport upload. This reviewed template was not installed or activated by the reviewer.

## Independent runtime checks actually executed

The candidate parser's existing selftestHostedEvidenceParser was executed in a functions.exec V8 isolate, without a Node runtime. Both equation57 and coherent12 passed their complete Unicode/text and binary two-part fixture; each rejected 7 malformed transport cases, 5 foreign consumer/receiving-job/scope cases, and 5 malformed Base64 cases, and passed 3 SHA256 standard vectors and the UTF-8 vector. The returned records explicitly state that actual producer evidence was not received.

The root verifier was also constructed in that isolate. Its actual parseLosslessJson API returns {value, number_tokens, original_text}; using that API, the decimal integers 18446744073709551615 and 9007199254740993 were preserved exactly as strings under value and as complete original number tokens, with the original input text unchanged. This check does not parse a rounded Number and then attempt to recover the integer. It is limited to syntax and lossless-number handling, not a substitute for the full archive suite.

No actual producer logs or archives were downloaded for this review, no Lean/compiler execution was performed, and no receiver consumer was launched. Successful transport remains distinct from semantic review of all compiled audit declarations. In particular, the Coherent12 preset binds the CoreAudit440d subset; it does not establish completion of the original full Coherent action.
