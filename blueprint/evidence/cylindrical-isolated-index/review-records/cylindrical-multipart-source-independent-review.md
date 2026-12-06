# Independent source review: cylindrical multipart publication transport

**Reviewer:** `/root/paper_frontier`  
**Date:** 6 December 2026  
**Verdict:** PASS within the bounded publication-transport source-review scope. No material blocker or source edit is requested.

## Exact reviewed bytes

| File | SHA-256 |
| --- | --- |
| `package_cylindrical_multipart.py` | `0102bed4268834ca796d5f2cf03b8602bdeb469b769f1a326638e367bfa2928a` |
| `reconstruct_cylindrical_file.py` | `94ab482cb2c36d98e3f99fb553f3bc7bfc67b9a05873099d0357f710733a51e9` |
| `cylindrical-multipart-transport-recipe.md` | `578fc09dcd25f9461689d3287c65c983b2bbd0607699fb5ac30f3547229adbc8` |

Both Python files were read in full and passed syntax-only AST parsing. Neither was imported or executed by this reviewer. No part creation, reconstruction, compiler, staging, integration or GitHub operation was performed.

## Preservation and transport contract

The adapter operates on exactly the accepted, hash-bound pre-integration stage, verifies the original v1 support inventory against all stored bytes and checks that the complete input file set has no extra files. It requires a new disjoint output directory outside a Git checkout. Symlinks and unsafe paths are rejected. The original source-stage fingerprints are checked again before completion.

Exactly two logical files are partitioned: the original 16,809,784-byte provider ZIP, SHA-256 `b2a94cb232207142828a3a158e2bf96b2f3e4bf0dfb34ae50ae8a761904afb90`, and the 16,585,995-byte external artifact inventory JSON, SHA-256 `e743d44b17446cb8a49352c8450603f20ae41626337ff598b2ed324f284ad2e0`. The configured 6,291,432-byte chunks imply three parts per file, with final sizes 4,226,920 and 4,003,131 respectively. The configurable cap is 8 MiB. The critical-text archive and every other source-stage file keep ordinary byte-for-byte transport.

Every written part is hashed on disk. Each deterministic parts manifest binds the logical original path, whole-file hash/size and ordered part indices, offsets, names, sizes and hashes. The completed parts are streamed again and must reconstruct the original whole-file hash and size. Duplicate, missing, reordered, additional or changed parts are rejected. The standalone helper uses a new exclusive `.partial` destination, checks the written reconstruction and creates the requested final path with an exclusive hardlink; existing destinations are not overwritten. Failed attempts may leave partial output, as the recipe states.

The live archive descriptor preserves the original ZIP digest and byte count while replacing its unavailable physical path with `originalPath`, the representation tag and a separately hashed physical parts-manifest locator. The external-foundation descriptor likewise preserves `inventorySha256`, uses `inventoryOriginalPath`, and explicitly identifies its reconstruction manifest. Neither original content hash is misrepresented as the hash of a parts manifest.

The v2 support inventory separates all physical stored files from the two reconstructed logical originals. It includes the parts, manifests, transport record, copied tools and historical wrapper/inventory records; its deliberate self/outer-certificate exclusions preserve the existing acyclic hash structure. The original candidate, producer records, receipts, source referee and mathematical acceptance fields retain their original bytes or values. The previous wrapper and v1 inventory are explicitly historical provenance with their original reference base. Review of the exact assignments and the complete restored-wrapper equality guard found no additional certificate mutation. The final outer wrapper is written last.

## Unchanged proof acceptance and remaining operational gate

The frozen stager remains SHA-256 `122f7a7b7d42410235999d4a653279eeba9d2a0ba99f05ff522e1406af528f00`; the integrator remains `d1dc44ea788251ec7d24f6ea5623dded9df04fd410b6bcd4fc2009d25923f326`; the accepted source referee remains `828560d0f628ff4279cf03f82229248c93f3bc387a9b8609f8db429598c8ace0`. These hashes were checked during this review.

The current integrator does not read the archive path or external inventory path. Its strict source, original receipt, audit and explicit final-certificate-hash predicates remain unchanged. Consequently an integration pass alone is not multipart verification. Root must separately inspect the actual produced partition hashes against the six prepared blobs, verify reconstruction, and explicitly approve the new outer wrapper SHA-256 before integration/publication. This report approves the reviewed source transformation, not an unexecuted output or a completed publication. It grants no new mathematical, node-status or merge result.
