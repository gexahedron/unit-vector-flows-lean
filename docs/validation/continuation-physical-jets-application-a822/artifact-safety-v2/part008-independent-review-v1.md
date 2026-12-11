# Independent disclosure review of exact final part 008

This review independently inspected the precise final chunk implicated in the automatic upload rejection. It does not retry or authorize a transfer, and it does not accept a Lean build.

- Whole ZIP: `740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673`; **4,401,584 bytes**.
- Final part: **[4,194,304, 4,401,584)**, **207,280 bytes**; SHA256 `be31b8951ee855ce61ef014a1b24ec60974b00830ff58b901f5d816b0d2d5ab6`.
- The staged `proof-artifact.part-008.bin` is byte-for-byte identical to that interval.

| Kind | Member | Whole ZIP overlap, end exclusive | Bytes |
| --- | --- | --- | ---: |
| deflated-member-payload | verification-provenance/source.json | [4194304, 4381906) | 187602 |
| data-descriptor-crc32-and-sizes | verification-provenance/source.json | [4381906, 4381922) | 16 |
| local-file-header-and-public-member-name | verification-provenance/toolchain-and-packages.json | [4381922, 4382003) | 81 |
| deflated-member-payload | verification-provenance/toolchain-and-packages.json | [4382003, 4382584) | 581 |
| data-descriptor-crc32-and-sizes | verification-provenance/toolchain-and-packages.json | [4382584, 4382600) | 16 |
| central-directory-144-reviewed-public-member-names-and-zip-metadata | container | [4382600, 4401562) | 18962 |
| end-of-central-directory-counts-offsets-no-comment | container | [4401562, 4401584) | 22 |

## Complete intersecting member inspection

The first overlap is a compressed tail of `verification-provenance/source.json`; the entire 5,021,448-byte decoded member was inspected. The second is the complete `verification-provenance/toolchain-and-packages.json`; its entire 1,699-byte content was inspected. Both decompressions pass CRC32 and match the archive inventory SHA256 values.

Both source hash maps contain exactly the 17,015 paths tracked at public proof commit `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5`, with identical before/after values and only 64-character lowercase hexadecimal digests. The remaining fields have the expected action, proof/tree, controller/run, 13 owned roots, and 12 unchanged core dependencies. The 19 copied source/configuration files and 12 core source files were independently matched to exact Git source bytes. No repository file bodies are embedded in these two overlapping members.

The package member contains exactly the ten package names, public GitHub URLs and immutable revisions from the public proof lockfile, plus a compiler digest. Repository visibility and the proof commit/tree were independently re-read using GitHub API metadata. No credentials, environment dump, private source text or opaque additional payload occurs in either member.

All 144 central-directory records, their filenames and metadata, all local headers and descriptors, and the final end-of-directory record were parsed and checked. There are no extra fields, comments, encryption, ZIP64 records, trailing data or unexplained bytes. Every name belongs to the inventoried proof artifact. Secondary scans found no credential indicators.

**Result:** No disclosure concern was identified for this exact final part. Its entire content is accounted for by fully inspected public proof/package provenance and checked ZIP framing. Full digest maps are metadata: this review does not fetch or rehash excluded archival file bodies. The prior automatic block remains a separate decision; no upload, retry or alternative transfer was attempted.

Machine-readable review SHA256: `2d86ff3fc7087fd2cc722443f5b863341166621c9ea45f9c0c1a0f5c87ad8326`.
