# Independent evidence review: checkpoint 3

Reviewer: `/root/paper_gap_review`; implementation owner: `/root/cache_and_build`.
2026-12-09. **PASS as internally coherent dependency qualification and strict per-module diagnostic evidence.** This does not accept the complete scoped Audit, the original action contract, all transitive axioms or the conjecture.

## Independently reproduced checks

- All **261** manifest entries match their recorded byte counts and SHA-256 digests.
- The checkpoint-2 qualification base matches both stored compressed and decompressed hashes. Applying checkpoint-3's recorded delta and serializing with its specified canonical Python JSON format reproduces the exact result hash.
- The reconstructed qualification contains **2,923 project** and **8,290 external** modules. Each has all six output identities. The qualified project subset is closed under its recorded project import edges; no external module is reported missing.
- The **103 passed** receipts all have exit code zero, stable inputs, the pinned Lean executable and compiler digest, warnings as errors, one compiler worker, six output identities and the preserved log digest. Every imported artifact digest in every passed receipt binds to the same snapshot's qualified artifact, fresh passed output or authenticated runtime member. No missing or conflicting import binding was found. All 103 currently present source files still match their compiled receipt hashes at review time.
- The snapshot has **two failed** latest receipts and **six blocked** receipts. These are retained as failures, not counted as passes. Both failed owned sources have separate corrected-source hashes in the progress report. Later live retries are outside this frozen review.
- The six owned strict passes in this snapshot are `FiniteHPrism`, `FiniteHPrismClass`, `FiniteHPrismClosedDifference`, `FiniteHEndFrames`, `FiniteHRoundReadback` and `FiniteHPhysicalFrame`. The complete Audit has not passed in this snapshot.

## Runtime hardening independently checked

I independently reread and hashed all **18,209 present runtime members**, without using the diagnostic driver's hash memoization. Every digest matched both the checkpoint runtime report and the original authenticated release inventory. This read 2,921,429,658 bytes including symlink targets. All 13 symlink targets also matched their original inventory entries. The original inventory file and preserved provider metadata match the report's hashes. The present members and 52 documented omitted static/auxiliary members form an exact, disjoint partition of the original 18,261-member inventory.

This is an independent byte-level identity check against the preserved authenticated inventory, not a fresh network authentication or redownload of the release archive. The checked runtime includes Lean/Std/Init artifacts and dynamic runtime libraries; the omitted entries are recorded explicitly.

## Driver and scope review

The checkpoint driver now requires the old receipt's stored compiler identity, successful exit/stability flags, exact Lean executable, warnings-as-errors flag and preserved log hash before it may reuse a previous local pass. This addresses the first checkpoint-2 hardening point. Runtime qualification addresses the second. New diagnostic compiles still record actual Lean-reported imports and before/after source/input stability. The shared lock serializes preparation and compilation; I did not mutate the active namespace or run a compiler.

The snapshot documentation correctly treats these data as diagnostic evidence. New sources and Audit changes after the snapshot require the refreshed closure now being prepared. Final scoped acceptance still requires its own current-source root build, exhaustive axiom audit and independent original-action review. The relative-index mathematical claims and broader node status are not inferred from cache qualification.

## Source binding

| Reviewed evidence | SHA-256 |
| --- | --- |
| `checkpoint-3/manifest.json` | `9e0ae61cbae252a481f0c8b16972f6823e04bcbcd1df8cf5d1ecf54f4d1320de` |
| `checkpoint-3/qualification-delta.json.gz` | `a9a70dfe866da6b704fdf9ab62c0faa46a8139e27bf83fcdae9378cf2a613c5f` |
| `checkpoint-3/runtime-qualification.json.gz` | `d67d3ad388779252e0c0ebc15d69b51952d67cfaf75fa8dec6ca2142edd07f5e` |
| `checkpoint-3/progress-summary.json` | `d2d147ca43666d854c10bcae94e70e0c9c88f540be79f3c78445612a1c03156c` |
| `checkpoint-3/tooling/qualified_build.py` | `34310ec844e6f90a46187b3a23b33e2cc97c4ea7117ffd51ffbf096cb46fdfee` |
| `checkpoint-3/tooling/dependency_scout.py` | `68021751b96db992872efb7d83d836a055a9f094bdf83473fbcf625d4607f227` |
| `checkpoint-3/tooling/snapshot_checkpoint.py` | `033e0b1c96d6b698eed79d2caa1f6bec2dfe54acca931fea943f5d44cd3faad6` |
| `checkpoint-3/source/owned-source-hashes.json` | `b47a05640f77c47b8ca51b8aadb798201f29ee3c209068eb95851791880c4e0f` |
| `checkpoint-3/source/contribution-manifest.json` | `31016eaa8228a7cc70c19cd5a6d33e6bddc02e8c136ed64ac27a91ee453fcd11` |
