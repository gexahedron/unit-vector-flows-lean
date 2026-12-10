# Independent final original-artifact and fresh-transcript acceptance

Date: 2026-12-10 UTC. Reviewer: `/root/archive_binding_review`, a non-author of the Lean proof, producer, verifier, collector and recovery helpers.

## Bounded verdict

**ACCEPTED for the original phase artifact's integrity, fresh owned-root records, source/output/input consistency within the explicit limits below, and archive binding of the complete prior semantic reviews.** All ten real verifier streams and their final completion marker were recovered independently. The actual fresh audit is byte-identical to the entire previously reviewed canonical transcript. No remaining mismatch was found in this evidence scope.

This is a separate human review. The original machine report still says `independent_mathematical_review: pending` and `full_action_acceptance: false`; those fields have not been edited. This review, together with the three identified prior full semantic readings and their binding supplements, discharges their original-archive binding condition. It does not accept or construct the separately owned equation-continuity prerequisite, change the original action's metadata, or claim a full Jain-conjecture proof.

## Distinct immutable executions

| Role | Source / run / attempt / job |
| --- | --- |
| Actual Lean producer | e781f88e356706c1aa09a6e30b2601e0ef811de2 / 48425272066 / 1 / 148737072694 |
| Original-artifact verifier | b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8 / 48450063674 / 1 / 148823697410 |
| Data-only log collector | af62197ab0d6bc0593e918de6cbc0a644666e3b4 / 48456386643 / 1 / 148845416192 |

Producer tree: b7c1c42932ac4e74bf2cb0451f228f891ff875f5. Verifier tree: 36a3302ea27633321cfc9a8c82c53b32bb313083. I independently fetched the verifier run and attempt-specific jobs: its single job completed successfully from 01:53:24 to 01:56:42 UTC, and all six reported steps succeeded. The verification step ran from 01:53:27 to 01:56:40 UTC. I separately fetched the collector's successful job, which ran from 02:32:52 to 02:33:50 UTC.

The exact verifier script is blob 8d22ad034c0f99789514e15379c2a9ff4327108c, 50,866 UTF-8 bytes, SHA256 03fcc6f934aaf931242e3b2fe392b6f54418ffc31e370485f8bf55877de9e559. I fetched and rehashed it, read its archive/receipt/audit/source-graph logic, and read the prior full non-author source review and bounded API-header correction review. The unchanged producer pins are blob 124f3f6280cccbfec2d1cc0167f080ac676de5a8, 598 bytes, SHA256 604b2fd7625a0d29d4e90c45a916e8a2a3091963320c5e70a6f76e83b09d2e9d. No CI environment was fabricated and no compiler, verifier or archived program was executed by this reviewer.

## Complete original log recovered as bytes

Data commit: 3a1b0dfffcbbb3b5504d023546a2c93fad002e3c; tree: 76f52673bfb74b39a5dba6f518bc8465b3b31858; sole parent: e217512d9255978ad13acc6f20daae113f12a71a. The only added subtree is `blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-verifier-log-48450063674-20261210`, Git tree f970077f713642f1e2dc70cd61f60b188213faca.

I independently fetched every one of the 477 ASCII-base64 parts. For each I checked the encoded size, SHA256 and Git blob; canonical Base64 decoding/re-encoding; and decoded raw size, SHA256 and Git blob. Concatenation used only the exact indexed raw bytes without separators or normalization. The full result is 31,253,232 bytes, SHA256 1a2d461a5e742bca75b52effbf86a205b6ee565f163b91d697c31e0ee46e1a66, Git blob d6199a525cc904652f3d7eb3d58b9a917c5d50f0. A strict full UTF-8 decode/encode round trip reproduced that SHA256.

The collector manifest is blob 88d4543e89f0fbb50b4c35cace7a1542954eb85e, 248,635 bytes, SHA256 d88cb66f7f96e5da4e4e72d08963e5a22078ccfaa15c76e85aea3cf11b066a1d. All 16 saved API snapshots independently reproduced their recorded bytes/hashes/blobs. Their original verifier run/attempt/job/source identities match my separate live reads. The collector metadata remains distinct from both producer and verifier metadata.

My complete Merkle comparison to the fixed data parent found 605 unchanged frontier entries, four changed existing tree objects including the repository root (three proper ancestor paths), one added owned subtree, and 495 new regular 100644 files: 477 parts, 16 identity snapshots, manifest and README. No existing leaf, source, gate or workflow was changed or deleted. This is a complete pruned tree comparison, not the truncated compare endpoint's file list.

### The observed timestamp BOM correction

The previously reviewed strict recovery helper correctly refused the actual raw log at line 638: GitHub's combined log contains a U+FEFF directly before that timestamp. Independent scanning found exactly 15 such characters, all at column zero before a timestamp: line 1 is nonprotocol; the 14 protocol lines are 638, 1126, 1614, 2102, 2590, 3078, 3566, 4054, 4542, 5030, 5518, 6009, 6500 and 6986. There is no BOM in a JSON payload or another location.

I reviewed the additive helper at e572a77af676108e0d38fdd9f1657d85c3e05624, blob 13abcbb9a216ab293fd9268948c6e45e1ca9c1fb, 34,869 bytes, SHA256 eb5116fe2cc65adb52e6586d9ba2e46235d6205745e4a66dbbf03b95796c01a7. Reversing only its one regular-expression extension and six added synthetic tests reproduces the entire older helper byte-for-byte. The new prefix accepts at most one BOM, solely immediately before a syntactically valid timestamp. It does not trim, rewrite or skip payload bytes, alter the original whole-log hash, loosen stream/identity/acceptance checks, or change the accepted verifier-source hash. All 44 synthetic tests passed independently against the actual b47 source, including rejection of double, untimestamped, misplaced and malformed-prefix BOMs.

Only after this source review did I run the new data-only recovery helper on the unchanged, whole-hash-bound real log. It recovered exactly the ten prescribed streams in order, validated each original 3,072-byte protocol chunk and whole-stream digest, and required all stream ends and the final completion marker.

## Exact recovered streams

| Stream | Original bytes | SHA256 |
| --- | ---: | --- |
| manifest.json | 70164 | 9a2aa6c19a4fa84e3db9f20329730ba179bed16463ddd7c7b4158f12b6d09c73 |
| run/plan.json | 7952 | b0677736d23657579e6229f5352bec59d94ec082eec5870d03f447d2e0c328f9 |
| run/summary.json | 9110 | 7f5f69e05def6f204c060b554f95e77af0c272953822a0cf4ada7973305f9172 |
| run/strict-results.json | 409844 | efb0b9ada4f3859d8a65325f0fdaf6e6f48ab7f3302cfb7445dfd669bad5fe60 |
| run/strict-inherited.json | 17437110 | 987c8644fc04b530367c6bbd5f38aac35a1a40d1935297a7f0afebbb5b30f222 |
| validation/equation-phase-integration-scope.json | 142515 | 1b4098ef45219e070600aa0ba6aa2c9c5c58e75876bc4bc7a8b62d276e0a1a8a |
| validation/equation-phase-integration-audit-transcript.json | 909 | 3b9efad40919143932b5fb7a543eb8415ab7058693bbfe6841c85853536138c5 |
| source/blueprint/evidence/continuation-physical-phase-20261209-0b33/integration-main-0909d32d-generic/inventory.json | 183567 | fc9be8f7e45435ac93bf875200239cc12a770a221cf086f164ca5e712e44f338 |
| run/logs/JainFirst.Unconditional.ContinuationPhysicalPhase.EquationIntegrationAudit.log | 1039804 | 4dc5de943756331eb98f8b761e672a06555dc3b8f0d9e4d902ca6fe325c8f83b |
| verification/producer-source-graph.json | 2963781 | f1004f1485a02ad43258c068ce0b99c17854c10d670968d3f3b7a0147632c240 |

The total recovered stream content is 22,264,756 bytes. The fresh audit stream itself is exactly the 1,039,804-byte canonical marker stream; no timestamp stripping or JSON reserialization was needed for that original archived file.

## Original archive, fresh records and included outputs

The successful, source-pinned hosted verifier actually downloaded original artifact 16346667288, named `continuation-equation-phase-integration-0b33-48425272066-1`. Its 20,889,345 ZIP bytes are bound to SHA256 20150f2508ebca08f68731c8a05109036e35bf771d41cdf0675b245c592f544f. The original inner tar digest is 26a516e841070e41f35a65ea83431af4356d2722f8b09020a5fc73124505dffc. Its successful real report records rehashing all 302 included manifest files, archive/source/receipt consistency, and the complete transcript. Those files comprise 49 source files, 210 owned output companions, 37 logs, four run records and two validation records. The original manifest is separately present and bound above.

I independently reparsed the actual recovered documents and recomputed: the exact 35 unique planned roots; matching summary/plan/source hashes; passed exit-zero stable-input fresh receipts for every root; preserved official compiler hash; warning-as-error, one-worker, M10000 commands; all six exact companion paths per root and their manifest/receipt hash equality; compiler-log bindings; both complete driver-log manifest entries; and exact source scope. The original 210 binary companion payloads were rehashed by the actual hosted verifier. I did not download or rehash those binary payloads a second time in this V8 review.

The recorded compiler SHA256 is db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00. Across the 35 receipts I recomputed 1,267 recorded input occurrences: 492 included owned inputs bound to their archived companion hashes, 429 borrowed strict inputs bound to the preserved inheritance records, and 346 external input records. The inheritance document contains 41,028 borrowed records and explicitly reports stable inputs with dependency-progress-only acceptance. Every borrowed path/source/hash record shape was checked.

**Qualification:** the verifier checks saved stable dependency-input records as records. It does not download omitted dependency binary bodies, install or rehash a new compiler binary, replay Lean, or newly qualify the entire dependency cache. My record comparisons preserve that boundary. No original-machine flag was strengthened to imply those actions.

## Source closure and exact reviewed source binding

The separately reconstructed graph has 3,191 unique project modules and 28,883,392 source bytes: 3,100 original pinned-main modules, 56 predecessor implementation modules, 34 owned implementation modules and one integration audit. I independently checked exact plan-root equality, unique source and dependency-order inventories, each project import's presence and strict earlier position, complete root reachability, canonical source paths and hash/blob formats, all selected-root source hashes against the plan and manifest, and the total byte/classification census. Its hash is f1004f1485a02ad43258c068ce0b99c17854c10d670968d3f3b7a0147632c240.

All 34 owned source rows reproduce the exact Git blobs and SHA256 values recorded by the three previous non-author semantic reviews. Their archived source hashes agree as well. I separately fetched the primary22ae and integratione781 phase directories: all 36 primary files, including both primary audits and CONTRACT, have identical Git blobs in the successful integration. The only two additional integration files are EquationPredecessor.lean and EquationIntegrationAudit.lean.

The graph is a source graph, not inherited binary namespace evidence. Its `compiled_here` and `dependency_artifact_qualification` remain false. It does not claim a separate fresh primary Audit or NativeCoreAudit execution. The actual fresh integration audit covers the exact primary inventory restriction already checked by the original global reviewer (258 public heads/55 bodies over 33 owners), plus the adapter's seven heads/two bodies.

## Complete mathematical-output binding

I also independently fetched the complete original producer job log again: 2,439,092 UTF-8 bytes, SHA256 444eec402bba39f5ecde89a07081df640a20f3cc5dcd2eab24f469ba433888f3. After removing only the timestamp/diagnostic prefixes before markers, both complete original 1,372-row blocks are directly string-equal to the entire recovered fresh audit file. This is direct equality of the untouched marker/JSON strings, in addition to digest equality.

The complete 1,372-row fresh audit is 1,039,804 bytes with SHA256 4dc5de943756331eb98f8b761e672a06555dc3b8f0d9e4d902ca6fe325c8f83b, exactly matching every prior complete transcript review. I recomputed the ordered required-name/owner/kind inventory, all expanded-body names, actual-origin public bindings and type fingerprints, unique origins, every owner subtotal and axiom summary, and the final corroboration.

There are 265 public types (188 theorems, 57 definitions, ten inductives and ten constructors), all 57 bodies, 1,015 actual-origin recursive axiom records, 34 owner records and one total. The recursive axiom distribution is 292 empty, eight propext-only and 715 standard-three sets. The permitted set is exactly propext, Classical.choice and Quot.sound. Export/private flags are independent: 704 exported-only, 310 private-only and one both, totaling 1,015.

| Prior semantic scope | Owners | Heads | Bodies | Origins | Exact subset bytes | Exact subset SHA256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| core_geometry | 18 | 111 | 23 | 288 | 307075 | 4b56fc70a4b4d9868bf71ebdb0e499efde985e2f750d887f99a17806339a21dd |
| analytic_reference | 9 | 58 | 5 | 164 | 152287 | a93ea8cbb2afb7398052e5745043517836f71be99589ed2fb13d8689f2078a87 |
| signed_phase | 7 | 96 | 29 | 563 | 580097 | ac1fa5fbd34ffac5df610ff2d275d804cbcc4eb281f6a62de3b184da84b713b5 |

I fetched and rehashed all three complete prior review files. The original reviewers personally read their respective full elaborated types/bodies and sources. I do not attribute those readings to myself: my new contribution is independent recovery, record verification and exact binding of those already completed semantic readings to the actual original fresh archive. In addition to the full and subset marker hashes, all 154 individually tabulated analytic/signed type hashes and all 34 tabulated body hashes were independently recomputed and matched.

The accompanying three binding supplements identify each original reviewer/report/blob and its exact fresh subset. No changed type, body, source, premise, sign, retained family, norm or tube radius was found. Thus there is no new mathematical payload requiring a renewed semantic reading.

## Publication and mathematical boundary

The later full-phase Conditional-scope opinion at `reviews/non-author-full-phase-conditional-scope-22ae26ad.md` distinguishes the completed universal same-family deduction from the remaining equation-continuity construction. The earlier semantic reports' Open/pending sentences record their historical checkpoint; their explicit fresh-stream binding condition is now met by this review. Their mathematical conclusions are not enlarged.

The accepted primary result remains the complete original phase deduction for a supplied retained family satisfying its same-family predecessor certificate. The exact adapter transferring the full-fibre readout law and native/C1 gauge certificate is compiled and archived in integration only. It is not silently inserted into a primary-only main landing. The existing equation-continuity prerequisite is not accepted here. This result is neither a uniform Floer inverse nor the later shift-uniqueness/correction/index argument.

The prior complete semantic/paper reviews found no mismatch within the owned normalized physical-phase construction, so this evidence binding requests no manuscript change. Final current-main reconciliation, the concrete Conditional registry update and actual landing remain root/publisher responsibilities. This review moves no ref, publishes no peer archive and modifies no proof, gate or action record.

## Reproducible evidence

- [Original producer](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48425272066/job/148737072694)
- [Actual successful original-artifact verifier](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48450063674/job/148823697410)
- [Data-only collector](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48456386643/job/148845416192)
- [Complete durable original verifier-log packet](https://github.com/gexahedron/unit-vector-flows-lean/tree/3a1b0dfffcbbb3b5504d023546a2c93fad002e3c/blueprint/evidence/continuation-physical-phase-20261209-0b33/hosted-verifier-log-48450063674-20261210)
- [Exact bounded BOM-aware recovery helper](https://github.com/gexahedron/unit-vector-flows-lean/blob/e572a77af676108e0d38fdd9f1657d85c3e05624/blueprint/evidence/continuation-physical-phase-20261209-0b33/artifact-verification/recover_verifier_log_api_accept_bom_0b33.js)

The adjacent JSON report preserves exact identities, every recovered stream binding, the unmodified machine report, all source bindings and the independent numerical recomputation.
