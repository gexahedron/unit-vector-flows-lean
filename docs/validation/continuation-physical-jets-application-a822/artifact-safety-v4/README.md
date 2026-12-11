# Fourth proof packet: bounded content and part provenance review

**No sensitive indicators were detected in the specified full text/JSON/log/setup/C inspections or the separate bounded binary/reference inspection.** Every member has an identified public-source/build-evidence role. This report provides readable evidence for publication review; it does not itself grant publication authority or prove that arbitrary encoded hidden data cannot exist.

## Exact packet and checked source

| Item | Commitment |
| --- | --- |
| Artifact | `hosted-fourth.zip`, **9,933,423 bytes** |
| ZIP SHA-256 | `f41d525f6d27472a4cf856fa3a93ab5331bfa4e1615cc6bc83dc64bffc200d02` |
| GitHub artifact ID | `16311777131` |
| Producer run / job | `48356443837` / `148490844075` |
| Public repository | `gexahedron/unit-vector-flows-lean` |
| Proof source | `e5c73b8dd1ce617983554552d2610fa97e990345` |
| Proof tree | `3265e65c6b0e1fd2b00ee6911ec033ccd0e27f2a` |
| Complete compiler-evidence review | `hosted-fourth-evidence-review-v4-corrected.json`, SHA-256 `9cf645e056a6ca15601fa5c9d7e6138a4309d0013350b814a94803c6fbf4859b` |

The authenticated producer and independently obtained artifact digest bind the packet to its source. All thirteen roots passed the fresh evidence gate. That compiler result is separate from this disclosure review and remains conditional on the original mathematical predecessors as documented by the independent contract review.

The ZIP has **325 unique safe regular members**, **324 inventoried files plus the inventory**, and **73,452,942 uncompressed bytes**. Every inventory hash and CRC passed inspection. All local headers, data descriptors, compression types, and the final directory/end-record extent are accounted for. There are no encrypted entries, comments, extra fields, unexplained gaps, or trailing data. The original ZIP was hashed again after inspection and remained unchanged.

## What the archive contains

| Identified content role | Files | Uncompressed bytes |
| --- | ---: | ---: |
| build/source/receipt inventory | 10 | 23,513,969 |
| compiler/audit logs | 15 | 659,676 |
| compiler version / numeric memory data | 4 | 1,835 |
| exact public Git copies | 19 | 148,391 |
| generated C | 13 | 4,472,142 |
| Lake output hashes | 91 | 1,456 |
| module setup JSON | 4 | 26,402,706 |
| Lake trace metadata | 13 | 273,043 |
| Lean binary facets | 130 | 17,148,320 |
| Lean reference JSON | 26 | 831,404 |

The **19 source/configuration/checker copies** match immutable public Git blobs exactly. Source-inventory filenames are tracked at the same commit, and the before/after hashes are unchanged. Compiler outputs are associated with the authenticated build and exact source/import/output commitments; no independent deterministic reproduction of every byte is claimed.

The other material consists of ordinary compiler outputs, Lake scheduling metadata, strict receipts/inventories, public source/output hashes, the emitted audit, compiler versions, and numeric Linux memory counters. No user documents, credential files, arbitrary process-environment dumps, or unrelated payload members were found. Standard GitHub runner paths identify the public repository's CI checkout and installed dependencies, not private local user or agent workspaces.

## Full textual inspection

All **195 nonbinary members** were UTF-8 decoded and scanned in full for the reviewed credential, key, authentication-header, signed-URL, email, phone-shaped personal-data, credential-file, and private-path patterns. JSON was parsed and decoded keys/values were scanned unless their entire schema was constrained more strictly. **Zero pattern candidates were found**, so no sensitive values were emitted.

All four module setup JSON files satisfy the exact seven-field schema. Plugin, dynamic-library, and options fields are empty. All **154,785 import-artifact path occurrences** match the exact module name, a public project source or locked package, and the standard hosted workspace layout. There are no extra free-text/environment fields.

All thirteen generated C files identify the corresponding owned public-source module in their Lean-generated header. A lexical pass additionally decoded **660 C string literals**, including octal/hex/Unicode/simple escapes, and found zero sensitive indicators in their decoded contents. No C was compiled or executed. Strict-import/inherited inventories and all compiler/audit logs were included in the text/decoded-JSON inspection. Their paths and hashes are ordinary build evidence; absent dependency payload bytes were not downloaded for this review.

## Independent binary and reference inspection

`ownership_audit` independently checked **130 binary facets** and **26 Lean reference JSON files**. All binary facets have the expected compacted-region format, Lean 4.36.0/compiler revision, and inventory hashes. Every reference file is valid version-5 JSON for the expected source-bound module. The thirteen source blobs match the immutable proof commit.

The independent UTF-8/UTF-16 and decoded-JSON scans found zero credential, private-path, or personal-data indicators. All **1,922 printable runs of at least 24 characters** were classified: **934 exact public-source fragments** and **988 identifier/version-like runs**, with none in the other-string class. The independent report also maps each binary/reference member's compressed range to the part IDs below.

This review did not execute, deserialize into Lean, import, or extract compiled facets. Expected serialization format and bounded string inspection are positive provenance evidence, not a proof of absent arbitrary binary encodings or a substitute for complete semantic decoding.

## Every original 512-KiB part

The original archive has **19 consecutive parts** at 524,288 bytes each except the final 496,239-byte part. The following SHA-256 values bind the original byte sequence; concatenating these exact intervals reconstructs the original ZIP. `part-member-mapping-v4.md` lists every intersecting ZIP member for every part, while the JSON retains exact payload/header endpoints and role byte counts.

A compressed byte interval maps to member payloads, not one-to-one to individual uncompressed source lines. Full underlying members were inspected. No splitting, renaming, re-encoding, alternate route, or upload was performed by this review; the suggested filenames describe the repository's existing original-sequence convention.

| Part | Original ZIP interval | Bytes | SHA-256 | Payload roles |
| --- | --- | ---: | --- | --- |
| `000` | 0–524,288 | 524,288 | `94417e64f297228143ce083de4cf96b2d8fc0fd9a27a6c577737c81a7c1b30eb` | build/source/receipt inventory; Lake output hashes; Lake trace metadata; Lean binary facets; Lean reference JSON |
| `001` | 524,288–1,048,576 | 524,288 | `09d42ee13c695485552515f381cc3bbb061b86ab2a8c1e718b022f34ce987442` | Lake output hashes; Lake trace metadata; Lean binary facets; Lean reference JSON |
| `002` | 1,048,576–1,572,864 | 524,288 | `91bef80803d02403a2a20ebce5a337ef751b4529a204a8c0ec6294872ce9f1bc` | Lake output hashes; Lake trace metadata; Lean binary facets; Lean reference JSON |
| `003` | 1,572,864–2,097,152 | 524,288 | `d00bd70e4b6e3d546ac1530c3d3f489a6cc61631fb1f867aad27565f51be9b55` | Lake output hashes; Lake trace metadata; Lean binary facets; Lean reference JSON |
| `004` | 2,097,152–2,621,440 | 524,288 | `f07eb8fd34dd0240fbf9f9ece5636e911958380cdf71b618b4c20a067b57ba39` | generated C; Lake output hashes; module setup JSON; Lake trace metadata; Lean binary facets; Lean reference JSON |
| `005` | 2,621,440–3,145,728 | 524,288 | `e614b13acf60a579e89a02b9683f36a4815b0099f93a51821ce600da0152f52b` | generated C; Lake output hashes; module setup JSON |
| `006` | 3,145,728–3,670,016 | 524,288 | `82488556b07a8d29258eab7d4becee03c41e0c829a1758ba2ae1d5062c67c4a2` | generated C; Lake output hashes; module setup JSON |
| `007` | 3,670,016–4,194,304 | 524,288 | `5309bfb7dc31cff49b37df148762f09f718e3730cb4ebc4589d7abf351f02525` | build/source/receipt inventory; compiler/audit logs; module setup JSON; Lean binary facets; Lean reference JSON |
| `008` | 4,194,304–4,718,592 | 524,288 | `cbb2e6136f7a2f3c40e242622b6f9e3d29c5c2330d0eb65042f0a081a9a381c2` | Lean binary facets; Lean reference JSON |
| `009` | 4,718,592–5,242,880 | 524,288 | `6a1135202700bd83335a59c025c6760ef3afb2a6753f7177d1802ab81937b6a7` | Lean binary facets; Lean reference JSON |
| `010` | 5,242,880–5,767,168 | 524,288 | `a8596f71d9125c4ab7098540c6fae0c621e8eb1519fab9e77b76fdbe8a69e1fb` | Lean binary facets; Lean reference JSON |
| `011` | 5,767,168–6,291,456 | 524,288 | `96e84f4f763678d15ad1b918cee3c60ce035e1c5a5b1d33ca839e5cdfcaa9032` | Lean binary facets; Lean reference JSON |
| `012` | 6,291,456–6,815,744 | 524,288 | `bbaaaae282dfd8e9b59658a0cab76ad0e3dd9a4bfc745541607d7b4b158bdd7a` | build/source/receipt inventory; Lean binary facets |
| `013` | 6,815,744–7,340,032 | 524,288 | `16275b23d3f67195f7c9d81ef6f3c4a5457d95db4943ee093279b8b0ace9a6af` | build/source/receipt inventory |
| `014` | 7,340,032–7,864,320 | 524,288 | `c2997adc021e276f41c7058a15ecb95003b134e92b9a2f09fb1cca2f9948647b` | build/source/receipt inventory |
| `015` | 7,864,320–8,388,608 | 524,288 | `05ad00043bc255a9a03cd705bee6258bb4e89a45e9c1241adbd3427d9310a064` | build/source/receipt inventory; compiler version / numeric memory data; exact public Git copies |
| `016` | 8,388,608–8,912,896 | 524,288 | `19e500f2eec850b957de56259ea2bdd2598eedfa7e0035b42ff06f0a72522851` | build/source/receipt inventory |
| `017` | 8,912,896–9,437,184 | 524,288 | `e228f891d5e7efd4a00a57dc3b6323ee63cc6269312bfb3ead99db38d8413580` | build/source/receipt inventory |
| `018` | 9,437,184–9,933,423 | 496,239 | `018908d664bf976ffcf6d82af5870b8ce09b98bde417da73f0c1c14a30cd99ac` | build/source/receipt inventory |

## Limits and decision scope

There are no unexplained members or framing regions. Exact public-source copies are distinguished from authenticated compiler-derived content and runtime metadata. Residual limits are arbitrary encoded data outside the scanner's patterns, binary regions not semantically decoded, and the lack of an independent deterministic rebuild. None is presented as an identified secret.

The report is evidence for the parent's publication assessment under the user's existing authorization. It is not an approval bypass and does not resolve any future automatic-review rejection by itself. Any rejected action remains subject to its own review.

## Bound review files

- `text-container-and-parts-review-v4.json` and `inspect_packet_parts_v4.py`: complete content inventory, exact part/member ranges, schema checks, and redacted scan results.
- `binary-facet-review-v4.md` / `.json`: independent binary/reference review.
- `part-manifest-v4.json`: exact original part offsets, lengths, digests, and roles.
- `part-member-mapping-v4.md`: readable detailed range-to-member mapping.
- `member-inventory-v4.md`: complete 325-member readable inventory.
- `review-summary-v4.json` and `SHA256SUMS`: aggregate commitments and review-file hashes.
