# Independent review: Equation57-only 32 MiB evidence transport

## Result

PASS for the bounded resource-only code delta and its synthetic validation. The exact Equation57 preset may use a compressed selected archive of at most 33,554,432 bytes; Coherent12 remains at 16,777,216 bytes, and native V2 is unchanged. The original producer pins and every mathematical/receipt/facet acceptance predicate remain outside this resource adjustment. This review does not assert the actual Equation producer-selected archive fits 32 MiB: the failed original helper did not print its size. The revised helper will print that measurement before enforcing the cap.

## Reviewed immutable inputs

| Component | Exact reviewed base | Candidate | Candidate bytes | Candidate SHA256 |
|---|---|---|---:|---|
| helper | `10d4ffde45ffb7173161cfac04ecf8aba22aed97` | `f195ffebb1a3ee8c153083ab26b2f6ce13e1eee7` | 18646 | `d780c697c4edaf9487bb6031ab555b8d9dcaf43f1dc38adc950224d8bc2c9667` |
| parser | `ffa1726d9a2c4fb05658b741bac0b1d38eba098d` | `eecd7a4f7db2684acddad3b98ead6f30a49737d4` | 18621 | `e28ae0fa3c4026c6b107f9b8998b5433907c18223a77a0d6ebced120e7c362fe` |
| root | `244ea3928e9375afb65c1f3e66d190092cfebf82` | `7e33545c4a4885cc5174887f24a6674ff4649bfb` | 37996 | `98833f148f5629208e46e0aec9be4dd5054945cfb9dbba93786c697bfeec8d81` |
| workflow | `ade1b83438eb16b0494481e5a6749bd66181343a` | `427cd5d69c724d83c2e1d563813e0ff0d16f6331` | 5048 | `52a45321bb6bdbbb80018f074abe3f61fb6e0c6bb9683d1d4919d6fca4e4737e` |

The unchanged receiver is `4558461c149b15609297e9144af930476c33e9e0`, 39,833 bytes, SHA256 `7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95`. All four candidate bodies were independently fetched and rehashed. The complete authored literal-delta record is `cd0ac2099b078e08b442e5cc8d7e753f95d5eb2a`, 7,729 bytes, SHA256 `6b38e4aab28ccd5c08e19936f0287593a7e8377ce796b41c22cc2755f586bd75`.

## Exact source review

I computed independent full line diffs, then reversed every listed literal replacement on each candidate. All 15 operations have the stated occurrence counts and reconstruct the exact reviewed base byte-for-byte: helper 2 operations, parser 5, root verifier 7, workflow 1 operation replacing its two helper Git pins. No other code bytes differ.

The helper selects its limit from the closed literal map keyed by the receiver-validated pins scope. It records `archive.stat().st_size` once, prints one flushed `JAIN440D_ARCHIVE_SIZE` JSON marker with scope, measured compressed bytes, and limit, then checks that measured size. The size marker is outside the framed evidence payload and does not replace the existing READY, part, archive, or full-payload hash anchors.

The parser and root verifier derive their cap from the independently supplied expected scope after validating it against the existing closed preset inventory. They do not accept a sender-declared numeric cap or infer scope from root count. Both Base64 decoders retain a default 16 MiB bound, allow only the literal 16/32 MiB values, and enforce the decoded length before allocation. Their conservative encoded-length guard scales from 24 MiB to 48 MiB only when the already selected Equation cap is 32 MiB; the decisive decoded-byte limit remains 32 MiB.

Only the required new helper SHA256 is cascaded into the root verifier and the two exact helper Git-blob checks in the template. Existing consumers that used helper `10d4ffde45ffb7173161cfac04ecf8aba22aed97` must remain paired with original root verifier `244ea3928e9375afb65c1f3e66d190092cfebf82`; the new root intentionally requires new helper `f195ffebb1a3ee8c153083ab26b2f6ce13e1eee7`. There is no cross-version acceptance fallback.

The receiver, exact 57/12 module sets, all original logs and six facets per module, provider/ZIP/inventory/runtime/compiler/source joins, no cached-owned-facet rule, metadata text comparisons, gzip/tar/PAX checks, lossless integer parser, vendor bundle, permissions, credentials, and workflow execution controls are unchanged. The limits remain 32 parts, 2,490,000 weighted bytes per part, 256 MiB selected bytes, 64 MiB metadata text, 65,536-byte inflater chunks, and the same source-derived tar expansion/member/header budgets. Native V2 files are not modified by this delta.

## Original failure corroboration

I read the saved complete failed receive log `ca9ed5145552af518b1bee30a2d215573bafd802`, without another provider job-log request. Its traceback is exactly the former helper prepare line 173 compressed-archive cap at 09:46:43 UTC, reached after the unchanged receiver returned and the helper checked its complete-result/root/log/facet assertions. No actual compressed-size number was printed. This is control-flow evidence of the completed receiver checks; this review does not turn it into independent reception of the original archive/receipts.

## Executed test receipt, checked against exact bytes

The author's complete test receipt is `773714d2acf351abc1a724270c6fba797ce5058b`, 19,262 bytes, SHA256 `e039c25ad75576dd850110c6140bb4d4079b71fcc9c6a477d3ea2cdccaf357f7`. I independently fetched and hashed it, checked every candidate source binding, recomputed all five embedded original stdout/stderr log byte counts and SHA256 values, fetched all five standalone log blobs, and verified exact equality with the embedded logs. The original small-test sources and fixture/vendor pins are retained from the previously reviewed package.

| Complete executed output | Git blob | Bytes | SHA256 |
|---|---|---:|---|
| receiver-tests.log | `89128e8c014d2925e01ac6c67ebb617d4dda2d99` | 1364 | `a53cb48e157900c302959d3d0660cd7ffe31d1b1a6929e8ffeade82cf45fa984` |
| helper-tests.log | `149954b12632b643dbda7021d54a6fa0adadfc81` | 252 | `6f426f413d98b02605778db806de7f71c695a4b4c71cef7db54121968fecc8f5` |
| parser-tests.log | `ac4a3ef3e61b1283c4ea5dc97062d0fe17bb5193` | 570 | `46b521a80ab556e0345e3400664316fb8590d7c1119e463797ae107140b25bc1` |
| small-roundtrip-tests.log | `afef8f25188e814a728d1766618f7345dec90ba0` | 4593 | `098f105b1f77d307a8a46d8cbc572cc93a465be2d7bcbf3b242e6c67bbe64567` |
| large-archive-tests.log | `f322b5b6b845bcd68b2ff52b81a4c1dbf58752db` | 2257 | `c93e7b312673299197001cf76a825eb0e9c8045709af6ebf677c67ae53cce4d4` |

I read both new large-fixture scripts in full: Python `a07afb746b52975340b301d1e92be54f47df6206` (8,789 bytes; SHA256 `cd6e1f96419b3ed51b90b353d34329e97e3949c491ec44197f7e1c8b2ffa392a`) and JS `6d4a01675b05009c8ca6bf584027070a94b44810` (3,073 bytes; SHA256 `6922cae7ea1ee70bbf41c92d4389b19cd953caa145ad30aac23a163bd61d6426`). They execute the real unchanged receiver, revised prepare/emit helper, revised parser, and revised root verifier with the pinned pako source. One existing private facet is replaced only inside an explicitly synthetic fixture by deterministic incompressible bytes, and every corresponding fixture receipt/inventory/provider/outer-archive hash is rebuilt consistently.

The actual author execution used Python 3.12.16 and Node 24.22.3. Its outputs establish:

- All nine retained receiver methods pass, both helper selftest scopes pass, both parser selftest scopes pass, and the two retained small full-pipeline tests preserve every original record/log/facet with 15 malformed-input rejections per scope and exact integer tokens.
- The Equation fixture's actual gzip archive is 18,002,428 bytes (SHA256 `43aafb26f404b82b3b1b4ec4945a814b6f9a859fd098dfb46e77b8dedeb0fda4`), so it exercises the newly admitted interval above 16 MiB. Real helper prepare/emit, parser, and root verification pass across 11 parts. All 57 logs, 342 facets, 410 regular members, original checkpoint, and original compressed archive bytes remain present and verified. The large facet is 17,891,328 bytes, SHA256 `4a52de364f58bdcf0b0312dd351c264f0a0760af42b567527a63ef372e381557`.
- The Coherent fixture's actual gzip archive is 17,915,729 bytes. Its real helper rejects at the retained 16 MiB bound after printing the correct size/cap marker and before any READY marker or transport report. Explicitly test-only over-limit framing/direct recovered data then exercise the independent parser and root backstops; both reject for their size bounds. That bypass exists only in the negative-test script and produces no accepted evidence.
- The root verifier rejects an Equation archive size above 32 MiB. Its decoder rejects the large Equation archive under the retained default 16 MiB cap and rejects an unrecognized 24 MiB cap. Negative tests check their exact rejection reasons.

## Separate independent executions

I also executed the candidate parser selftests directly in functions.exec V8 for both exact scopes. Independently of the author fixture, I exercised the candidate parser and candidate root Base64 decoders with an actual 16,777,217-byte decoded input and actual 33,554,433-byte decoded-input representation. Both decoders accept 16 MiB+1 only at the 32 MiB cap, reject it at 16 MiB, reject 32 MiB+1 at 32 MiB, and reject a 24 MiB cap. The complete independent result is:

```json
{
  "parser_selftests": [
    {
      "scope_preset": "equation57",
      "complete_unicode_text_and_binary_fixture": "passed",
      "split_parts": 2,
      "malformed_transport_cases": 7,
      "foreign_consumer_or_scope_cases": 5,
      "malformed_base64_cases": 5,
      "sha256_standard_vectors": 3,
      "utf8_vector": "passed",
      "actual_producer_evidence": "not-received"
    },
    {
      "scope_preset": "coherent12",
      "complete_unicode_text_and_binary_fixture": "passed",
      "split_parts": 2,
      "malformed_transport_cases": 7,
      "foreign_consumer_or_scope_cases": 5,
      "malformed_base64_cases": 5,
      "sha256_standard_vectors": 3,
      "utf8_vector": "passed",
      "actual_producer_evidence": "not-received"
    }
  ],
  "decoder_tests": [
    {
      "component": "parser",
      "bytes": 16777217,
      "coherent16_rejects": true,
      "equation32_accepts": true,
      "unknown24_cap_rejected": true,
      "equation32_plus_one_rejected": true
    },
    {
      "component": "root",
      "bytes": 16777217,
      "coherent16_rejects": true,
      "equation32_accepts": true,
      "unknown24_cap_rejected": true,
      "equation32_plus_one_rejected": true
    }
  ]
}
```

I did not rerun the author's full Python/Node large archive pipeline. I verified its exact executed script/log bindings and results as described, and performed the separate V8 checks above. No real producer archive was downloaded by this review.

## Disposition

The narrowly scoped Equation32 transport revision is supported by exact source review and the exercised resource-boundary tests. It is suitable for incorporation into the owned Equation consumer with its exact original producer inputs and separately checked actual consumer integration. A real archive above the new cap, a payload beyond 32 parts, or any provenance, scope, receipt, body-hash, or facet mismatch must still fail. No Lean proof, producer plan, mathematical action status, acceptance rule, branch/ref, or workflow activation was changed by this review.
