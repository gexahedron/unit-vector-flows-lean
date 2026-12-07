# Independent executable and packet acceptance

## Verdict

**Accepted.** The executable evidence and stored build certificate for both
actual continuation endpoint contributions pass this independent review at
published proof source `ef9e339665dee67d3ce70daf437f0691c383873d`, tree
`9f4475fd1ce664d23a1d5672e54a22511a488858`.

This verdict covers the exact 13 compiled roots, their source/input/output
lineage, both exhaustive actual-origin audits, the adopted dependency bytes,
and the actual stored packet. Mathematical interpretation of the original
paper actions is reviewed separately in `final-parser-repairs-review.md` and
the preceding contract reviews. This verdict does not assert an unconditional
proof of the full Jain conjecture or promote repository nodes by itself.

## Fresh compilation and exact source

All **11 implementation roots and two audit roots** completed actual native
strict Lean compilation. I independently checked their **78 actual output
parts**, the byte-identical published copies used by subsequent roots, raw
compiler logs, successful receipts, actual source hashes, and before/after
source/configuration/direct-import maps. Every recorded main imported output
has all five companions bound in those snapshots. Owned imported files match
the actual freshly published parent files, not merely a source version label.
The successful commands used the recorded native Lean compiler with
`-DwarningAsError=true` and `-j1`.

Every compiled owned source and both contribution manifests match their blobs
in the published proof commit. Historical per-root plan commits are preserved
unchanged: individual source hashes and the exact six-part dependency graph
provide the final common binding. No single monolithic invocation or fresh
whole-project replay is claimed. Failed diagnostics, source-error attempts,
and the earlier resource-limited cap audit are excluded.

The optimized audit sources were separately reviewed for exact domain
preservation. Outside the single-scan enumeration blocks and distinct-prefix
progress statements, their acceptance checks and evidence emission remain
byte-identical to their published predecessors. Their complete private,
generated, and public declaration domains are unchanged. Buffered progress
messages do not isolate import or enumeration timing.

## Both executed exhaustive audits

I checked every row of both actual compiler transcripts, including literal
required names, actual originating modules, kinds, public/export status,
matching type fingerprints, and every recursive axiom list. The compiled audit
code checks closed elaborated public types. Per-origin and total summaries
were independently recomputed from individual rows, and the required public
inventories match the actual source declarations.

| Contribution | Implementation origins | Required public heads | Actual-origin declarations | Private flags |
| --- | ---: | ---: | ---: | ---: |
| Endpoint caps | 7 | 62 | 292 | 129 |
| Endpoint area | 4 | 16 | 92 | 72 |
| **Total** | **11** | **78** | **384** | **201** |

The public heads comprise **56 theorems, 20 definitions, and two inductive
structures**. Every actual-origin recursive axiom set is contained in exactly
`propext`, `Classical.choice`, and `Quot.sound`; the observed union is all three.
No additional axiom occurs. Private/export flags are independently recorded
and are not treated as a disjoint partition.

The archived raw audit logs, parsed readbacks, and independently reviewed rows
were compared again during packet verification and agree exactly.

## Adopted dependencies and final continuity

The project/input byte pass checked **27,788 actual files / 3,639,113,641
bytes**. It covers all six outputs of the 2,867 original adopted project
modules, their recorded input frontier, the 12 additional required historical
modules, the exact PlanarCollar recovery, and source/configuration/compiler
bytes. The remaining external pass checked **50,442 actual files /
5,175,675,349 bytes**. Together, the passes cover all **8,290 external package
sources and 49,740 external artifact parts**. Both passes had zero missing,
mismatched, or unstable files; complete expected and observed maps are retained.

Historical strictness remains explicit: the original 2,867 project modules
comprise **15 strict and 2,852 ordinary** accepted historical compilations.
The 12 additional historical modules have strict receipts. The separately
replayed old `ContinuationPlanarCollar` module reproduced all six exact
accepted output parts and is not one of the 13 new roots.

The final native-header graph contains the same **2,893 project and 8,290
external modules and logical source paths** as the graph used for dependency
review. Only three owned import-record lists changed during compiler repairs.
The previous graph remains unchanged and is archived alongside the final graph
and their equivalence record.

At the final quiet check, all **50,442 retained external fingerprints** matched;
**23,820 legacy artifact** resolution/size/timestamp checks matched; and I
explicitly rehashed **3,968 current source/configuration/compiler files
(45,736,210 bytes)** with no mismatch. No artifact required a mutation-triggered
rehash. The older project/input report did not retain historical inode/time
fingerprints: this review does not invent such a comparison or claim another
full-body scan. Its prior verified bytes, final source equality, recorded
resolutions, sizes, and change/modification timestamps remain explicit.

The deleted original 1,041,862,870-byte transport ZIP was authenticated during
recovery by the build agent before this reviewer could rehash it. My separate
provider authentication, compact ZIP/metadata checks, and actual adopted-body
checks are retained. **No independent rehash of that deleted ZIP is claimed.**
The standard Lean 4.36 distribution remains the trusted compiler runtime;
this is not a bootstrap verification of Lean itself.

## Stored packet: independently verified actual bytes

The certificate has **6,033 regular archived files**, totaling
**303,672,938 uncompressed bytes**. Its ordinary gzip-compressed tar payload is
**42,125,960 bytes**, stored in **11 ordered parts** of at most 4 MiB. I
independently concatenated and hashed every part, streamed the tar archive,
and checked every entry's bytes, length, canonical path, regular-file status,
and uniqueness against the index. I did not execute the archived verifier.

The readable manifest, index, sources, receipts, strict plans, six-part
snapshots, output bodies, raw logs, parsed audit rows, and approved independent
review files agree. Every copied approved review is byte-identical to its
already checked original. All historical review-index members are present
and unchanged. Every archived owned source was also compared with its actual
published Git blob.

| Bound object | SHA256 |
| --- | --- |
| Compressed tar payload | `e0506c43ed757130321e3816e466342c3c34f02fe6c0643c27914ad87c4d4836` |
| Packet index | `b12aadde03348b5eb05269416c528b01e018483fe27af402bd3346205b70a5a7` |
| Readable manifest | `4562e0b59c89a2f7f52a5cc3b636c17b37c439d8b8b8e2f8a39b4966dd788d6e` |
| Stored integrity verifier | `4b9fc40b700d1b1ccdeb57ce3319e84d15bff7bc5d24e2127fd2bb954e8e8b9e` |

The logical repository certificate path is
`blueprint/evidence/actual-continuation-endpoint-caps-19401/build-certificate`.
The inspected staging directory is
`/tmp/jain-19401eb4c944/final-build-certificate`.
I separately verified all **15 outer certificate files** at that logical path
in the final integration worktree: each is a same-file hardlink to the verified
staging file and each was independently rehashed. All hashes and lengths match.
This adjacent review is outside the immutable archive, avoiding a self-review
hash cycle. Its index records relative artifact paths, byte lengths, SHA256
values, and Git blob identifiers for publication checks.

## Latest-main compatibility

Incoming main `b9b96bdc63f64dcdb6f74a7b007403a07d609c1c` adds exactly nine Lean
modules relative to `85a4cf83d43b5f23fa464b4f6642cec7ba7cd6f2`; every addition is
outside the compiled closure. It changes no existing Lean source, compiler or
package configuration, or common compiler driver. All 2,880 inherited project
source blobs agree with the proof commit and both main baselines. It touches
none of the 13 owned source paths.

I then checked the literal integration commit
`280b81a8f9176659f8fc071c911923b7c4e87cec`, tree
`cb3a2ffad09b2ef9e43cadf74c0b88c5315b9afa`: all **2,893 compiled project source
blobs**, configuration, driver, and both contribution manifests agree with the
proof publication. Both original action statements and their ordered `needs`
arrays remain exactly equal to `original-action.json` at the old main, incoming
main, proof publication, and integration commit. The proof source remains
`ef9e339`; the graph baseline remains published main `b9b96bdc`.

## Rechecking this stored result

`packet-verification.json` records the independent archive check, and
`integration-packet-verification.json` records the final-path check.
`post-merge-compatibility.json` retains the literal source-blob and contract
comparison. The full pre-package root, audit, dependency, and continuity maps
are inside the certificate under `review/`.

The adjacent independent storage/coherence checker can be rerun without Lean:

```sh
python3 verify_packet.py --packet ../build-certificate \
  --commit ef9e339665dee67d3ce70daf437f0691c383873d \
  --output /tmp/endpoint-packet-recheck.json
```

Supplying `--repo` additionally checks the published source blobs; supplying
`--review-root` compares the archived review records with separately retained
originals. This recheck verifies stored evidence and record coherence. A new
native proof replay requires the recorded runtime, source, and dependency
paths, and mathematical interpretation remains a separate review.
