# Second proof artifact: content and provenance safety review

## Review result and decision boundary

**No credential, private-key, authentication token, signed URL, email, phone-shaped personal data, unclassified private host path, or unrelated environment payload was detected by the specified inspections.** The artifact contains source copies, Lean/Lake outputs, compiler diagnostics, and ordinary hosted-build metadata associated with the public repository and exact proof commit below. All members have an identified build-evidence role.

This is a bounded content review supporting the parent's assessment of an existing automatic publication rejection. **It does not authorize publication, override that rejection, or prove that arbitrary hidden information cannot exist in serialized compiler data.** No upload, retry, alternative transfer, compiler execution, artifact extraction, or source/data modification was performed by this review. The parent retains the decision about the original blocked action under the user's existing authorization.

## Exact artifact and blocked part

| Item | Exact commitment |
| --- | --- |
| Artifact | `hosted-second.zip` |
| Artifact bytes | `4,401,584` |
| Artifact SHA-256 | `740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673` |
| GitHub artifact ID | `16306929004` |
| Producer run / job | `48349680760` / `148466444110` |
| Source commit | `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5` |
| Source tree | `9ef513b9b119d05c339f8c7ebc9b4872f7f09d71` |
| Blocked member of upload sequence | `proof-artifact.part-004.bin` |
| ZIP interval, zero-based | `[2,097,152, 2,621,440)`; final included byte `2,621,439` |
| Blocked part bytes | `524,288` |
| Blocked part SHA-256 | `18ab17b807c427700317b16681cec05eb644ca2d2520828108c576aad1ec71ba` |

The exact interval was hashed and compared byte for byte with the staged repository part. Both the ZIP and part were checked again after inspection and remained unchanged. Earlier authenticated GitHub run/job/artifact snapshots bind the ZIP to the stated producer and digest. An independent GitHub repository lookup confirms `gexahedron/unit-vector-flows-lean` is public, and an independent immutable commit lookup confirms the source tree. The minimal public-identity snapshot is `public-provenance.json`.

## What the blocked bytes contain

The blocked interval intersects the compressed payloads of the following eight ZIP members. Every complete underlying member was inspected. **It contains no `.olean`, `.ir`, or other Lean binary-facet payload.** Its 524,288 bytes consist of **523,360 compressed payload bytes plus 928 ZIP header/data-descriptor bytes**.

The ranges below are half-open offsets into the original ZIP. DEFLATE compression does not provide a simple one-to-one mapping from an arbitrary compressed byte range to particular JSON fields, so the review covers each entire decompressed member rather than claiming such a mapping.

| ZIP member basename | Compressed payload overlap | Bytes within blocked part | Complete decompressed member bytes |
| --- | --- | ---: | ---: |
| `EndpointEquation.setup.json` | 2,097,152–2,129,393 | 32,241 | 5,277,282 |
| `EndpointJets.c` | 2,129,517–2,139,096 | 9,579 | 260,428 |
| `EndpointJets.c.hash` | 2,139,225–2,139,243 | 18 | 16 |
| `EndpointJets.setup.json` | 2,139,376–2,340,032 | 200,656 | 5,659,550 |
| `EndpointPaperGeometry.setup.json` | 2,340,174–2,573,786 | 233,612 | 6,582,919 |
| `PaperClosedLabels.c` | 2,573,915–2,574,605 | 690 | 4,306 |
| `PaperClosedLabels.c.hash` | 2,574,739–2,574,757 | 18 | 16 |
| `RetainedFamilies.setup.json` | 2,574,894–2,621,440 | 46,546 | 6,409,159 |

The four setup files contain only the module name, package identity, module flag, empty plugin/dynamic-library/options fields, and structured lists of imported compiled-module paths. The two C files have Lean-generated headers naming the exact public project modules. The two C hash files are sixteen-character hexadecimal Lake output hashes. Their role and contents are inspectable independently of the opaque compressed upload chunk.

ZIP framing is conventional and fully accounted for: 144 safe unique regular members, DEFLATE compression, no encrypted entries, no comments, no local/central extra fields, no unexplained prefix/gaps/trailing data. Local headers and every 16-byte data descriptor agree with the CRC and sizes. The end record agrees with the member count and central-directory extent. All 143 inventory hashes match; the inventory itself is bound by the whole-ZIP digest.

## Complete inventory and provenance classes

The archive expands to **54,240,576 bytes**. `member-inventory-v2.md` lists every member, category, byte count, SHA-256, and provenance class. Its categories are:

| Category | Files | Uncompressed bytes |
| --- | ---: | ---: |
| build-provenance-json | 8 | 5,056,993 |
| compiler-diagnostic-log | 1 | 17,145 |
| compiler-version-or-runner-memory-metadata | 4 | 1,835 |
| exact-public-source | 19 | 147,926 |
| generated-c | 7 | 1,534,687 |
| lake-output-hash | 49 | 784 |
| lake-setup-metadata | 7 | 43,447,988 |
| lake-trace-json | 7 | 17,238 |
| lean-binary-facet | 35 | 3,825,720 |
| lean-reference-json | 7 | 190,260 |

### Exact copies of public Git source

All **19 bound source/configuration/checker files** match their immutable Git blobs at the public proof commit exactly. They include thirteen owned Lean sources, the contribution manifest, package lock, toolchain/build configuration, and the unchanged checker/gate. The source-inventory paths are all tracked at the same public commit; their values are SHA-256 strings. The full before/after source inventory is unchanged. The earlier compiler-evidence review additionally verified the 3,314-module project source closure.

### Compiler-derived content

Seven public project modules have generated C, Lean reference JSON, and compiled facets. Their exact source/output bindings, actual incremental build lines, and inherited-byte continuity were already checked in the source-bound second-attempt evidence review. This associates the outputs with the authenticated build of public sources; it is **not** an independently reproduced deterministic-build proof.

The current build still failed incrementally and produced no fresh strict receipts or application audit. Content-safety findings do not change that compiler-acceptance status.

### Build metadata rather than source text

Lake traces/hashes, source/output inventories, run identifiers, timestamps, package/compiler versions, cache keys, and numeric Linux memory counters describe the hosted build. These bytes are not literal public-source copies. Their schemas and roles are identified and inspected; no arbitrary environment dump, credential file, user-document content, or user-home data was found.

## Text, JSON, setup, C, and log inspection

All **109 nonbinary files** decode as UTF-8 and were scanned in full. JSON, trace, and reference records were parsed; decoded JSON keys/values were scanned where their schema was not exhaustively constrained. The scanner records only locations/counts if it finds a candidate, never the matched value. It found **zero candidates** across the configured credential/private-data patterns.

The seven setup JSON files were checked more strongly than pattern matching alone. Every field is from the expected seven-field schema; plugins, dynamic libraries, and options are empty. All **254,893 import-artifact path occurrences** match the exact module name, a project-tracked source or a locked package, and the fixed hosted workspace prefix `/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean/`. There are no additional option/environment/free-text fields. These paths identify a standard public-repository CI checkout, not a private user home or a local agent workspace.

Generated C was inspected as text, never compiled. Its headers name the corresponding owned public-source module. A supplemental lexical pass decoded **289 C string literals**, including octal, hexadecimal, Unicode, and simple escapes, and found no credential/private-data pattern after decoding. Of these, 177 are exact owned-public-source substrings, 52 are identifier/version-like strings, four are empty, four are short syntax tokens, and 35 additional occurrences were located in installed primary Lean compiler sources. The remaining **17 occurrences (6 distinct strings, at most 10 characters each)** were not attributed verbatim by that limited source search. Their hashes/lengths are recorded without content in the supplemental JSON. No sensitive pattern was found in them; they remain explicitly unattributed generated strings rather than being silently asserted to be public-source copies.

The diagnostic log is the already-bound 43-error Lean elaboration log. Memory metadata contains numeric Linux counters and the numeric configured memory budget only. No private local filesystem paths, arbitrary process environment, or additional unrelated files were found.

## Independent binary-facet review

`paper_contract` separately inspected all **35 binary facets, totaling 3,825,720 bytes**. Their hashes match the artifact inventory and all have the observed Lean compacted-region `olean-v2` / `4.36.0` prefix. Installed primary Lean `Environment.writeModule`, `saveModuleDataParts`, and compacted-region source explain the five binary facet kinds; the independent report records those source hashes.

The binary review scanned UTF-8 and UTF-16LE/BE at both byte alignments for eighteen categories of credential, private-key, authentication, signed-URL, email, and private-path indicators and found zero. All **440 ASCII printable runs of at least 24 characters** were classified: 348 identifier/version-like strings and 92 exact public-source fragments, with none left in the independent review's other-string class. Seven `.ilean` companions are valid version-5 JSON naming the exact seven public source modules.

The serialized binary sections were not imported, executed, or completely semantically decoded. Their expected format, producer/source association, inventory hashes, and bounded printable-string review are positive evidence of origin and low apparent disclosure risk; they do not prove the absence of arbitrary encoded hidden data.

## Limits and unresolved scope

There are no unexplained archive members or framing bytes. Nineteen files are exact public-source copies; the remainder is classified build-derived content or hosted metadata. The main residual limits are the serialized binary payloads' unexamined semantics, the 17 short C-literal occurrences not attributed by the limited verbatim search, pattern recognition's inability to detect every possible secret/encoding, and the absence of an independent reproducible build. None is presented as an identified secret.

The rejected action remains the same binary-part publication action. This report does not propose splitting, renaming, re-encoding, moving, or routing the artifact to avoid the rejection. A parent decision can use the readable findings and exact commitments without disclosing any binary payload.

## Exact public source-copy bindings

| Public Git path | SHA-256 of exact source copy |
| --- | --- |
| `JainFirst/Unconditional/ContinuationJets/ApplicationAudit.lean` | `2bcb31365ae0583c97ad679af3df78a57706c58a702c642e3a64e9490cb262b1` |
| `JainFirst/Unconditional/ContinuationJets/CentralFixed.lean` | `ca6b0fea5328f9f8b8c55b55349c2c44424ef898f49ff730a74c6930afd12583` |
| `JainFirst/Unconditional/ContinuationJets/CentralMoving.lean` | `b78ffff7ad4c62aaa479835e0d6c87b89fd6c8c69115ddf55caecbcdc8dd9a7a` |
| `JainFirst/Unconditional/ContinuationJets/CentralPaperGeometry.lean` | `96d66420e5e6c4a7a24ee9ca3284bc8617459bf738a7d57cf4182895ce1671ad` |
| `JainFirst/Unconditional/ContinuationJets/CentralRecovery.lean` | `65cf8d363d93061d786b99c3023af75ffb17ba0b3559e3e9f83e8d696fc0bf90` |
| `JainFirst/Unconditional/ContinuationJets/CoherentFamilies.lean` | `8bb6de3a4ab7e05b69faca10ace8f0eeb69fc4f4cb2bc8595a7bdf350b1df552` |
| `JainFirst/Unconditional/ContinuationJets/CompactApplication.lean` | `2b35260a4aaff0ef94efe793ddffde4f30addda5a3e838f2f8c34e5396ea85b0` |
| `JainFirst/Unconditional/ContinuationJets/EndpointEquation.lean` | `74d3b31c6bae2fc3f34d1e488ba0f6757048de0c4d6621d37a33e6d0797a359d` |
| `JainFirst/Unconditional/ContinuationJets/EndpointJets.lean` | `1efd60c273d37c3455817f67f4da9f1a9ae855a5903c83e0d40a349484d01100` |
| `JainFirst/Unconditional/ContinuationJets/EndpointPaperGeometry.lean` | `17d901cc08aaa22e9eab10fbac170f13aa746359eb24daec6ebbdfac58f3612d` |
| `JainFirst/Unconditional/ContinuationJets/Paper.lean` | `c849bfec7ab50972476c90d194fc145f8dee15edb3bb1d0027176a64d134522f` |
| `JainFirst/Unconditional/ContinuationJets/PaperClosedLabels.lean` | `13c2942591d1a4f15a2380e5de1e17d8bf144bee2979fb9ec1694efd858628be` |
| `JainFirst/Unconditional/ContinuationJets/RetainedFamilies.lean` | `a490924b658bc556929ad1d1722e48c272d98c8a4d0fe063cab210cb82ef58e0` |
| `ci/lean/contributions/continuation-physical-jets-application-a822.json` | `c57d0ad02a9cec16648c993e1394791bbef18f8ad7c64b2a44b54b84ff343bd9` |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |

## Evidence files

- `text-container-review-v2.json`: full per-member hashes, schema/path checks, redacted scan results, and blocked-interval mapping.
- `inspect_text_and_container_v2.py`: read-only reproducible container/text scanner.
- `generated-c-literal-review-v2.json`: decoded literal counts, public-source/compiler-source attribution, and explicit residual attribution limits.
- `binary-facet-review-v1.md` / `.json`: independent binary-format/provenance/printable-string review.
- `public-provenance.json`: minimal independently retrieved public repository/commit identity.
- `member-inventory-v2.md`: readable complete inventory.
- `review-summary-v2.json`: aggregate commitments and bounded result.
- `SHA256SUMS`: hashes of the readable review files and scanner.
