# Independent bfe9 cache qualification review

**Verdict: accepted for direct Lean dependency reuse only.** This is an independent review of the cache qualification boundary, not a successful fresh compilation, axiom audit, or blueprint acceptance. The application roots still require fresh compilation and exhaustive audit.

Reviewer: `/root/paper_contract`. Reviewed frozen run: `/home/agent/jain-a822/build/1796831794720206888`.

The paired JSON records exact evidence hashes, every checked source in the two donor closures, all donor output hashes, the rebound import payloads, and every producer/local Lake metadata observation. `review_bfe9_cache_v1.py` reproduces the byte checks without running Lean or modifying the cache, checker, source files, or metadata.

## The distinction is supported by the installed loader

The pinned installed Lean source `Lean/Environment.lean`, in `readModuleDataPartsOfMod` and `readIRPartsOfMod`, reads the main `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, and `.ir` payload files. The qualification also pins `.ilean`. Those functions do not use `.hash` or `.trace` to select or interpret declarations.

The pinned installed Lake source `Lake/Build/Module.lean` identifies `.hash` files as cached output hashes in `Module.clearOutputHashes` and `Module.cacheOutputHashes`. Its `Module.buildLean` passes `mod.traceFile` to `buildAction`; the trace participates in Lake build scheduling.

The repository's unchanged `tools/lean/ci.py`, in `dependency_artifacts`, inventories `path.parent.glob(path.stem + ".*")` beside each imported `.olean`. Consequently, its producer inventory includes Lake scheduling metadata beyond the compiler import payload. The frozen driver calls the unchanged `_strict_check_seeded` directly; that checker invokes the pinned Lean binary through the unchanged admission gate. This qualification is for that direct compiler path, not a claim that arbitrary Lake incremental scheduling state is interchangeable.

The distinction therefore permits qualifying identical compiler payload while retaining honest records of the nonidentical metadata. It does **not** justify claiming that the entire producer import inventory matches, copying invented metadata, weakening the common checker, omitting a differing Lean-readable facet, or using the cache as fresh proof evidence.

## Independent checks completed

The archive SHA256 was recomputed from the actual ZIP:

`5a08fa4a5a38953bae73e58fb1b4ac928fa3fc8927b774d2d6bce2d320ed7890`.

Its provenance records producer run `48297215790` and proof commit `84a38cf7e411084a7c2b0c036bb61591786d3087`.

Nineteen extracted entries were compared directly against bytes read from this digest-verified ZIP: source provenance, toolchain/package provenance, producer summary, plan, strict results, both donor logs, and all six output facets for each donor. This independently supplies the ZIP-to-extraction binding that the frozen driver relied on its preceding extraction to establish. The checks bind the current extracted evidence and private namespace payloads to the producer archive; hashing an extracted receipt alone would not have established this relationship.

| Check | Result |
| --- | --- |
| `ContinuationSmoothRecovery.Ends` current project source closure | All 3,030 module sources match the producer and frozen qualification |
| `ContinuationSmoothRecovery.Interfaces` current project source closure | All 3,031 module sources match the producer and frozen qualification |
| Both donor producer records | `passed`, exit code 0, inputs stable, expected compiler digest |
| Donor output facets | All 12 hashes match both extracted and private namespace files |
| Donor logs | Both match their recorded SHA256 and the ZIP entries |
| Actual import payload entries in donor receipts | All 30 occurrences, 24 distinct original paths, match the rebound local bytes |
| Compiler | Actual executable digest matches producer and qualification |
| Project/compiler configuration | `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `tools/lean/ci.py`, and `tools/lean/lean_gate.py` match producer source hashes |
| External packages | All 10 actual local Git HEAD revisions match the locked manifest, producer, and qualification |
| Loader/Lake implementation source | Current bytes match both pinned source digests |

These independent checks address the two bfe9 donor roots. The remaining inherited namespace continues to use the driver's separately recorded hosted, supplementary, and prior successful receipt qualifications; this review does not replace those receipts with a blanket cache assertion.

## Metadata differences remain explicit

The frozen qualification has 14 distinct producer `.hash`/`.trace` records:

| Observation | Count |
| --- | ---: |
| Local metadata matches producer bytes | 6 |
| Local metadata absent | 7 |
| Local metadata present with a different hash | 1 |

The six matching records are the `StripParameterTopology` payload hash sidecars. Its `.trace` differs. The seven absent records are the six hash sidecars and trace of `ContinuationBreakingFrames.Interfaces`. The paired JSON contains their full producer hashes, local paths and hashes, including null for missing files.

I independently recomputed the current local observations and checked they match the frozen qualification. None of these 14 metadata files was installed in the private Lean namespace. The actual imported `StripParameterTopology` and `ContinuationBreakingFrames.Interfaces` payloads still match their producer hashes.

Accordingly, **the entire producer import inventory is not byte-identical**. The qualification correctly asserts the narrower, relevant fact: exact direct Lean payload, with separately pinned and reported producer metadata. No metadata was rewritten or copied to conceal the differences. The common checker remains byte-identical to the producer's version.

## Evidence binding and remaining gates

Frozen qualification SHA256:

`5f2b0229145bd37d5511372ce8a5c618f922c03b0e89545324d77760f0fee7eb`.

Frozen driver SHA256:

`e567ca191ee35c6cfa5b9103d28b3f0a883e448786f0a52ba1c6272f79c2fb74`.

These hashes restrict the review to the inspected driver/qualification. The three requested new roots are explicitly fresh: `CentralRecovery`, `CoherentFamilies`, and `RetainedFamilies`. This review makes no assertion about whether they finish compiling. It also makes no assertion of axiom-audit or blueprint acceptance; both remain separate gates. Changes to inspected evidence, payloads, sources, configuration, or qualifications require revalidation.
