# Independent lossless evidence publication review

## Conclusion and immutable scope

**Accepted for transport and local packet membership.** I independently reconstructed the original run13 artifact from all fifteen published parts, compared every part with its original ZIP slice, and compared the reconstructed output byte-for-byte with the already accepted original. I then ran the unchanged acceptance checker against the reconstruction and official records extracted from the permanent provenance archive. It exited **0** with `accepted: true`. The original and replayed acceptance reports differ only in their creation timestamp.

This review is dated 2026-12-09 and was performed by `/root/rank_gaps`, independently of the multipart producer and common evidence exporter. It does not claim a new Lean execution, an already published evidence commit, or a blueprint status change.

| Identity | Exact value |
| --- | --- |
| Accepted mathematical source | `0fd6fcdf8cf404ab1b45fd589e537448ea84df43` |
| Tested integration | `8120a2aab65eb74d79555573b972817d1ce5447e` |
| Actual checked base | `91b15b1071cda809af2291ec25274899fa6ec472` |
| Run / attempt / job | `48199369452` / `1` / `147947418736` |
| Original artifact | `16236870084` |
| Original ZIP size | `7,692,358` bytes |
| Original ZIP SHA256 | `b92002efd363b2b4f49f6f948eb676e44437685cc1d86307e5ad650eb0eaf850` |
| Original ZIP Git blob | `3f04931d5aa865904fff0f3b975046ca1c2aac2a` |

## Reconstruction and permanent provenance

The first fourteen parts contain 524,288 bytes each; the fifteenth contains 352,326 bytes. I verified each ordered filename, offset, length, SHA256 and Git blob identity, then executed the actual reconstruction script. Its source has SHA256 `c756eeae8b3cbe3c6e2ca22a1b59d561cab29e853b4c4b88ebac15e42ff00156`. The script pins the full original identity, rejects duplicate JSON keys, missing or unexpected parts and symlinked parts, checks every part, and atomically publishes a new output without overwriting an existing file. The part manifest SHA256 is `2d3c74f9963af8926d655b8f8ed325105784f7e7fe7927a8209601f8610d3fbc`.

The permanent official provenance archive has exactly fourteen raw files plus its identical inner manifest. I checked unique complete archive membership, regular-file attributes, every original size/SHA256/Git blob identity, and **byte equality to all fourteen original files**. These include the final run, job, artifact, PR and integration APIs, full official job log, source/base APIs and raw commit objects, ancestry comparison, complete tree responses and the initial job snapshot. The six metadata/log identities used by the acceptance checker remain exactly those of the original accepted report. The archive SHA256 is `9fe8b7aaca87b1ade93ddab4b83235b87fb4a2d9ead83bccfe015bdb0f2de9cb`.

## Complete local packet membership

The final `accepted-run13/` directory has exactly **61 files and 8,980,986 bytes**. Its manifest inventories the other sixty files, all with verified sizes, SHA256 values and Git blob IDs; no file exceeds 524,288 bytes. I independently required the expected part set, all twelve compiler/driver logs including empty logs, all three receipts, all twenty-three review/checker snapshots, the provenance pair, reconstruction code, original artifact manifest, transport report and README. There are no extra, omitted or symlinked files.

Publication manifest SHA256: `39366024b121597c3301785a96c9b8eb95c04bfd0d2dd32421bd649d1dba3fb0`.

Publication manifest Git blob: `0c0dec7de5e8edc6f858eb61354d9783cc293ae3`.

The canonical ZIP retains its exact three original members. I verified all **94 inner inventoried files**, totaling **34,297,157 bytes**, and the identical inner manifest. This includes every one of the **60 native output bodies and companions** and the full **13,807,703-byte inherited-input map** with 32,851 stable inherited entries. Every exposed receipt/log copy matches its canonical inner-archive member byte-for-byte. The large bodies remain losslessly available inside the canonical ZIP; no producer summary substitutes for them.

The complementary mathematical and source reviews, original action, control reviews, unchanged checker and previous acceptance reports are preserved exactly. `review/contract.md` and `review/proof-map.md` are explicitly historical snapshots; I verified their bytes against the accepted mathematical commit. Their current parent-directory status prose may differ. The two externally referenced compatibility reports exactly match their recorded hashes and remain bounded to observed main `9b72de389a0bca559c23b5c757ba918ceeb589ed`. They are separate from the tested integration and are not represented as additional compiler results. I read the final README and its reconstruction, extraction, replay and snapshot explanations.

## Unchanged acceptance replay

The checker remains byte-identical to accepted source, SHA256 `11eb7a3ff69358952d86595ac035ae3ac80cf70608b6136f82cf712567be915a`. The replay used the reconstructed ZIP and the extracted permanent provenance copies, with mathematical source pinned independently to `0fd6fcdf8cf404ab1b45fd589e537448ea84df43`. It preserves every source, workflow, compiler-command, stable-input, private-output, origin-audit and original-action check.

The replay confirms **10 successful fresh compiler records, 60 owned outputs, 32,851 inherited entries, 322 originating declarations, 158 private declarations, 44 required public heads and 9 implementation origins**. The recursive axiom union remains exactly `Quot.sound`, `Classical.choice` and `propext`. The original action is unchanged. These counts come from the accepted run13 packet itself.

Replay report: `independent-reconstruction-acceptance-run13.json`, SHA256 `622a7245e80fe6136365afb4888d9b8c6545103f89875bbacbcac9ca82db208b`.

Original report: `independent-acceptance-run13.json`, SHA256 `747d7ffb3bba3dc13beef137740c54eeaf3abace46c2421fd96d72dac284b390`.

The companion `multipart-reconstruction-review.json` records the actual commands, exact sixty-one-file inventory, all relevant identities and bounded conclusions. Its SHA256 is `70851a82e7a97b96b633e8a0d2b47c5adcedc2e70240e5ce388ff0415015369c`. Remote published-tree membership and any later one-action blueprint promotion must be verified separately; this review has not edited proof sources, controls, claims or status metadata.
