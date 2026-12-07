# Fixed ed733 baseline: published-byte seed integration passed

The single authorized refresh from `17d2dbaa48f44af3feefa65c4b9b01af8035faec` to `ed7334d047a4842a17edac0e66e03afd1fc0381c` completed successfully. This is an immutable preparation snapshot, not a statement that main has stopped advancing.

Baseline: `/tmp/trine_blueprint_ed7334d_6e3577`.

Authenticated delta, full tree, payloads, and bounded verification scripts: `/tmp/trine_blueprint_ed7334d_materialization_6e3577`.

The normal `python3 blueprint/build.py` ran exactly once and passed. It checked the frozen graph, mathematical references, source preservation, final-proof reachability, DAG, structure/layout lock, and separate archive. There are 791 nodes, 2,312 arrows, and 235 archived nodes. Status totals remain 563 proved, 225 open, and 3 conditional.

All three claimed trine actions remain **Open**. The milestone data, catalogue, and complete source-audit bytes are identical to the prior 17d snapshot. Every original node, action contract, dependency, and peer status is preserved. The added Lean files are present as pinned sources; their presence does not change any acceptance status.

## Actual integration result

Root independently reviewed and approved the separate refresh helper `3caee109...` and published-output helper `cc5fb676...` before this run. The frozen binary helper `e082cc62...` remains unchanged.

The authenticated full target tree is untruncated: 13,286 entries, with all 517 tree objects reconstructed and checked. Its root is `424ad3f386d13e49746d42d3a192a09344173281`. The reconstructed prior tree matches its authenticated root `d12bf4b1f631521fb7cbee2029e1c3c10f7716fa`. Comparing the complete trees confirms exactly 257 additions, zero modifications, and zero removals; the API compare list matches that complete delta.

All 257 additions were fetched at the immutable target commit with base64 encoding and decoded without text normalization. Their 52,596,143 bytes were checked by SHA256 and Git blob both before materialization and after the build. This includes all 185 raw certificate parts, totaling 48,423,925 bytes.

The prior generated index had SHA256 `5087e46901b9353a48e930bb6235dc4241c7d5ae76cf283bbc9c7b173953cabe`, which differs from its originally published bytes. The approved seed restored those exact published bytes, SHA256 `0f5712be353c76a847c2f2876eec687805ce5481185bf5d53cb2bfcaf189b011`, after checking the prior receipt, manifest, unchanged target Git blob, byte count, and content hashes. The index was absent from the incoming delta, so this exercised the actual unchanged-output fallback. The normal builder then produced index SHA256 `e0c7d362e422a58bdc14a16d5d8e8facc2d4a0bf4ff7834232cff9ac1f37f047`; its only difference from the published index is the generated timestamp. The SVG, archived HTML, and bundled HTML remain byte-identical to the published versions.

The final non-provenance census is exactly 9,482 regular files: 9,478 inputs plus four generated outputs. Input bytes total 211,216,112. There are no unexpected files, symlinks, special files, shared inode aliases, or post-build input changes. All 2,400 active source fingerprints verify.

## Preservation and receipts

The complete immediate prior snapshot is unchanged (9,269 protected files). The earlier 35b9, 96e31a, and e097 snapshots are also byte-for-byte unchanged across their complete inventories (8,963; 9,037; and 9,038 files). The original 2,313-source evidence inventory remains SHA256 `a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343`. Frozen promotion controls and both prior and new refresh helpers retain their reviewed hashes.

| Receipt or manifest | SHA256 |
| --- | --- |
| Normal baseline receipt | `1a0de6699391fa92c245930cd74548a63da17ca5107baddff9e6b228de74afeb` |
| Actual seed and byte-preservation receipt | `dc064bb8753ad4755efe8d44e5c7d2053c0fee7a0cf1590e9ff7ba6c986686ab` |
| Materialization manifest in snapshot provenance | `1e2faee6c0e2ab9890eea596c10bbc4c4dc696290cad0fafcd2aa73561aed149` |
| Changed-source manifest | `958228a6e0c3b17d1c92fd18eef000568e93406dd4eee461730964a21934585e` |
| Exact pre-build published-byte manifest | `23f957a2bc243a977ab064a17685f665eadff0be1dd07c37a20f7a7509b12f6f` |
| Full-tree authentication | `6d392ac74be1961dd9c196c8aa7f715d0fb84c0855d86ebd31331d1bc68495bd` |
| Payload preflight | `29e04285479671114b84118739ede32d68f2e473dbcfb73141237dc2a9ea4332` |

The completed command used `/tmp/trine_published_seed_materializer_6e3577/refresh_baseline.py` with `--delta` and `--payload` from the preparation directory and the original `publication-required-sources.json` as `--protected-inventory`. Do not rerun it over this completed immutable snapshot. A later publication must authenticate its actual main base and apply any later delta separately.

This handoff establishes baseline materialization and preservation only. It does not accept the trine compiler evidence, change mathematical statuses, or publish to GitHub. The full equation checker still requires the authenticated completed overall run. The separately anchored equation archive remains transport evidence with its own pending acceptance provenance.
