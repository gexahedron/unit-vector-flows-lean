# Independent review: root-only owned archive verifier

Result: PASS for source and executed synthetic transport tests. This is a separate root-side verifier for the unchanged V2 transport; it does not modify the producer, receiver, helper, parser, workflow, source pins or mathematical acceptance gate.

## Immutable reviewed inputs

| Item | Git blob | SHA-256 |
| --- | --- | --- |
| Verifier, 31,468 UTF-8 bytes | 3bdeb624d3899d7b7b8160b338dcf51da5a72dbf | 8896137a42adbc50663bdd15b89451ab1ec186e9e855f3308c8b220b614e439c |
| Pako vendor, 46,859 bytes | 2535eafcc30cfc6bf138e8861723cdb8fd491a80 | ede2693a4a6a5126b9d35669062b358ecab6ae7b9b86a1cf302feb45a8514907 |
| MIT license | a934ef8db478453e38b2f29af67610916fa9fc99 | a04665b3b2de56c66730c1f720f528175739e4104f79073614aa611da1e85539 |
| Zlib notice | 88a8752470dc696bf358e9622cc164572436f688 | d8b499598e43d755ea8918448128259ff01820c50d94d5a48c8883d0a594ddb1 |
| Test source, 14,326 bytes | 416c1ceb8dccadc974b4aa8e5d002e18fedfa510 | 5b27ad6773d260ed02d65095f0532715704a924635ded8e690cc4a77cd48c9c3 |
| Compact synthetic fixture, 141,877 bytes | 93c7a1a5fce26a1bb45e3d7539370f6e03b3035c | d7e32e2e6df2223c7fcab883c4cf4721e37c3a477b886bcd193e201d5d144889 |
| Author's complete executed receipt, 12,476 bytes | e7646934a3af97c35ccfe1fcf610f8afda5ea7ec | a1682504038c9ef878e18d2fd1b9b2494c65d8c2c0b044f735116668ad9161ca |
| Vendor provenance, 2,315 bytes | 850fa71e8701d52fd3db16bd4882eef29b1ae882 | 12be3e85ed9b55610a58d93f250d1d974ef10e8af36c55467c4fd5ea1708873a |

I independently fetched every item and recomputed its byte count and SHA-256. I also fetched dist/pako.min.js, LICENSE and lib/zlib/README directly from the official nodeca/pako commit 3c06216518c259b569a5168dee867e6dabbe5160 and compared complete byte strings. All three exactly match the vendored copies. Pako is unmodified; both license/attribution texts are preserved.

## Verification and resource boundaries

The entry point requires the reviewed V2 parser result, independently supplied exact consumer identity, receiving job ID and original pins JSON bytes. It checks the receiver/helper source hashes, final receiver mode, complete 110-root receipt set, nine owned roots, nine logs, 54 facets, and the original full metadata scope. The original compressed archive's byte count and SHA-256 are checked before decompression; its base64 string is returned unchanged.

Pako runs only after verifying the pinned vendor bytes. The inflater uses a gzip-only window and 65,536-byte output chunks. Each chunk is checked against a tar expansion budget computed from the authenticated selected inventory before it is processed. There is no unbounded complete decompression allocation. The hard limits include 16 MiB compressed archive, 256 MiB selected output, bounded metadata/manifest/PAX text and bounded JSON depth/node counts.

The gzip checks cover the exact deterministic helper header, successful CRC/ISIZE verification by the pinned inflater, complete input consumption, total input/output agreement, a single stream, and explicit final ISIZE agreement. The tests verify that empty gzip members prepended or appended are rejected; this specifically checks the library's automatic concatenated-stream reset behavior.

The tar parser accepts the actual helper's sorted regular-file format, including its canonical single path-only local PAX header for long ASCII names. It enforces checksums, expected numeric fields, owner/mode/time fields, member ordering, exact path inventory, exact size and SHA-256 of all 74 regular bodies, zero padding, two end blocks and the exact 10,240-byte record boundary. Links, directories, global PAX, GNU long-name entries, duplicate paths, traversal, prefixes, size overrides, extra PAX records, orphan PAX and nonzero trailing bytes are rejected.

Only the original checkpoint.json and checkpoint.sha256 texts are collected beyond the eighteen already recovered original texts. All 54 facet bodies are streamed through SHA-256 without collecting their decompressed bodies. The result exposes all 74 verified member rows, twenty original text files, original metadata and the unchanged compressed archive.

The joins include consumer manifest to receiver report, text body to archive inventory, checkpoint provenance to independently pinned producer identity, full checkpoint inventory to all retained metadata/log/facet rows, and original provider/plan/summary/strict-results/inherited receipt identities. The full 110 records remain available. These joins support subsequent independent proof review; they do not substitute for checking the elaborated audit or the complete imported-cache provenance.

## Lossless numerical audit handling

parseLosslessJson preserves the entire original text, returns every numeric token as its exact decimal spelling, and separately records array-path token provenance and integer-versus-fraction syntax. This distinguishes a numeric token from an originally quoted numeric-looking string and preserves adjacent values beyond 2^53, UInt64 maxima, negative values and negative zero without BigInt serialization.

The ordinary metadata parser rejects unsafe integer conversion, duplicate keys, malformed numbers, invalid surrogate pairs and excessive depth/node counts. The lossless API is available for the actual Lean audit's large fingerprints. No audit semantics are inferred from parsing; original audit text remains verbatim.

## Independently executed tests

After reviewing the complete test source, I independently executed testRootOwnedArchive with the exact verifier, vendor and compact fixture above in functions.exec's pure V8 runtime. All 57 test groups passed. Their complete result list was exactly equal to the already published author receipt's test list.

The positive fixture was generated by the unchanged reviewed Python V2 helper and then passed through the reviewed V2 parser. It contains 74 regular members, 39 PAX headers, 563,200 tar bytes, 110 synthetic compiler records, nine owned logs, 54 facets and twenty exposed original texts. Its 105,009-byte compressed archive has SHA-256 582e6c5e7d5376a8d346c6171e5be09306d2d12b450b2834f956f0b59f056e84.

Executed rejection coverage includes changed vendor/consumer/job/pins, compressed digest/base64 errors, CRC and ISIZE corruption, truncation, both empty-member concatenation orders, two tar-bearing gzip members, trailing bytes, wrong gzip flags, tar checksum and inventory errors, unsafe paths, duplicate members, links and unsupported extensions, PAX path/size/duplicate/orphan errors, binary body corruption, padding/trailer errors and streaming expansion overflow. Further tests cover three SHA-256 standard vectors, six binary chunk boundaries, UTF-8 round trips and failures, exact wide-number tokens, quoted/escaped digits, duplicate JSON keys, invalid number grammar, depth and token limits.

The synthetic fixture is historical and predates the three later peer elaboration repairs. It is valid test data only. Actual producer pins must be built from the independently reviewed current source map and actual completed run, never copied from this fixture.

## Decision and remaining work

The exact implementation is suitable for the bounded root-side transport route. The existing V2 sources and protocol stay unchanged. No actual producer archive was received or accepted in this review; all execution described above used synthetic data.

Actual acceptance still requires the completed producer's independently bound source/control/runtime identity, the complete fresh strict receipts and input provenance, and independent reconciliation of the actual owned audit's 26 public heads, 13 definition bodies and recursive actual-origin Std3 results. Neither this review nor successful archive transport closes the mathematical action.
