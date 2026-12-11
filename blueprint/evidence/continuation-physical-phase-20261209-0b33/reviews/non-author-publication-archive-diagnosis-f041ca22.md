# Independent diagnosis: preserved historical archive rejected by the publication text guard

Date: 2026-12-10 UTC  
Reviewer: /root/main_refresh

## Finding

**The original primary payload contains one exact historical binary archive that the publication controller incorrectly treats as NUL-free UTF-8 text.** The archive is intact; it must remain inert preserved history. This is a publication-controller preservation gap, with no identified mathematical or manuscript mismatch.

The exact file is:

`blueprint/evidence/continuation-physical-phase-0b33/local-early-passes/evidence.tar.gz`

| Binding | Value |
| --- | --- |
| Immutable primary | 22ae26adfe77c13985f3ca9af270aec517201d19 |
| Undated evidence subtree | b63f43e8be19c41869733ba0afb182875f0c4a82 |
| Mode | 100644 |
| Git blob, independently recomputed | 7cfa910b29557f7d20c02531d0ffd7fb053b6a0b |
| Raw bytes | 116,442 |
| Raw SHA256 | fbd5197e7e3d84dde1aa12bc781453f661051845f2ecbaab9aa0aa8ffe8d15e7 |
| NUL bytes | 434; first at zero-based offset 22 |
| First ten bytes, hexadecimal | 1f8b08082e3d196b02ff |

I fetched the exact immutable file with `encoding=base64`, removed only the transport's LF line folds, and used strict canonical base64 decoding followed by an encode/decode equality check. I hashed the raw bytes without a text conversion. Both SHA256 and recomputed Git blob match the preserved object and recorded checksum. **I did not decompress, extract or execute the archive.**

A prior generic UTF-8 GitHub Fetch attempt rejected the non-UTF-8 response. That rejection was not evidence of corrupt bytes. The binary-safe request above directly establishes the binding.

## Actual failed execution

I independently fetched the official run and attempt-specific job metadata, the complete terminal log, and the exact source script.

- Run 48460354794, attempt 1; job 148858854977.
- Source f041ca2235ca57922295bf0c26579fb661fe9739.
- Workflow .github/workflows/continuation-phase-publish-0b33.yml.
- Job 2026-12-10T02:56:49Z–03:03:12Z; failure at 03:03:08Z.
- Exact script blob 5cf24d6792bc8ee131c384e0eb165c9d3e0ee2cb, SHA256 d2ccea3146c8a6798f5d3b7b430c6ba71934a3313ac856bc3e5bc4df80260470.
- Complete log: 18,968 UTF-8 bytes, SHA256 2ee56448256689a9b9a398e5f24b6de34c016d8629090a82b31b030769a00e0b.

The traceback points to line 643:

```python
require(b"\0" not in body and git_blob(body) == row["blob"], "NUL or mismatched owned payload")
```

This is before metadata overlay, blueprint generation, candidate commit and push. The error itself does not name the current file.

The controller's exact graft order first examines the 36 phase files and six other primary graft files, then the undated evidence tree in Git tree order. I independently recomputed the Git blob and verified no NUL for all those 42 earlier primary files and the 19 earlier undated text files. On the pinned payload the archive is therefore **entry 62 and the first file that fails the unconditional NUL check**. This is a deduction from the exact source/data order; it is not an invented filename in the runner's generic error.

## Complete undated payload census

The recursive subtree response is untruncated: 779 entries, including **609 regular files, all mode100644**. They total 3,180,517 bytes:

- 435 nonempty text paths, representing 429 distinct nonempty blobs;
- 173 empty diagnostic logs;
- this one binary archive.

I fetched every distinct nonempty nonarchive blob, totalling 3,034,022 unique bytes, and verified strict UTF-8 representation, zero NULs, exact byte count, returned tree binding and independently recomputed Git blob. Repeated paths are bound by their identical Git blob; all empty files have the independently checked empty Git blob. The archive was independently read and hashed as binary.

The companion inventory records every one of the 609 full relative paths, byte counts, hashes, NUL counts and classifications. This establishes that no second undated payload exception is indicated. It does not establish anything about a different future evidence tree.

## Preserved provenance and qualification

The adjacent checksum file, blob `76777da04b7af35c1c653ff24f07b68370a38916`, records the same archive SHA256. The README, blob `3b999d3b421ae81967f51f43da23e4b1a4edcb3c`, and manifest, blob `f22bee2d37870756b1c74e6c898a4e6dd48f1f68`, explicitly describe two early local source diagnostics for Readout and ComparisonContinuity.

The manifest retains their source snapshots, six compiler companions per source, logs, local invocation receipts, and borrowed-dependency receipts/input records. It explicitly has no complete contribution source commit and disclaims action, whole-contribution and integration acceptance. The checksum and README agree with the raw bytes just read.

This archive is preexisting historical evidence in exact primary22ae. Faithful publication should preserve those exact bytes. Preserving it does not admit its compiler outputs, strengthen its qualification, or replace the later accepted hosted artifact.

## Required bounded repair

Keep unconditional Git-blob equality for every owned payload. Permit only this exact fixed archive path to bypass the text-only NUL/UTF-8 requirements, and require its regular mode, fixed Git blob, 116,442-byte size and full SHA256 above. Preserve the exact two existing raw-log mirror exceptions and all ordinary text checks.

The publisher must not extract this archive, execute its contents, install a cache, load compiler outputs, or treat early diagnostics as new acceptance. No general binary extension/prefix exception is justified. Do not delete or re-encode the existing primary payload to satisfy the old text guard.

The concrete repaired script and updated script hash still require independent review before another execution. This diagnosis does not approve an unseen patch or change any source, guard, ref, claim, mathematical status, manuscript, cache or workflow.
