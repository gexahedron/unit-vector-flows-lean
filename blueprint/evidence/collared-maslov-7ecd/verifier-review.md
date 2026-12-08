# Independent local evidence-reader review

Review date: 8 December 2026. Author: `phase_design`; independent read-only reviewer: `gap_scout`; additional producer/interface review: the root agent. This record concerns the reusable local evidence reader, not acceptance of the Lean contribution.

Reviewed file: `blueprint/evidence/collared-maslov-7ecd/verify-evidence.py`.

SHA256: `eec93d377d5b83071c54d009309b45f0aa43b4bcc2fba7e09b3eafd1c2d2d015`.

## Scope and review result

**The reader passes independent source review within its stated scope.** It uses only Python's standard library, does not import the producer or common CI code, does not execute packet content, and requires no Lean runtime. It reads the original Actions ZIP directly and accepts independently obtained expected ZIP/run/attempt/PR-head/integration identifiers as command-line arguments. Optional expected checked/event bases can be supplied as well.

It checks the original ZIP digest, inner archive digest, byte-identical inner/outer manifests, every packaged file and complete inventory. Archive paths, duplicate entries, links, special files and size overruns are rejected. It binds the exact eight owned roots, source plan, compiler/configuration identity, producer metadata and cache provenance.

For a passing producer, it additionally requires exact integration parents and current committed source/configuration bytes, eight successful stable strict receipts, all 48 output companions, matching source/compiler/log hashes, and stable inherited-input records that exclude every owned output. The audit reader checks all declaration/origin records, the seven complete implementation origins, exactly 18 required exported heads, matching totals and only the three standard recursive axioms. The reviewed exhaustive Audit source and official Linux compiler digest are pinned in the reader.

The independent review identified two missing consistency checks, both implemented before this verdict: each owned direct import declared in a source header must appear with all six fresh companions from an earlier completed owned root, and repeated external input paths must carry identical digests across receipts. The reviewer reread both fixes and confirmed no remaining blocker within this scoped evidence-reader contract. The compact stdout verdict preserves the full atomically written JSON report.

## Executed verification and remaining limits

The final file passed Python syntax checking. It was exercised on the original failed packet from run `48177450542`, attempt `1`, ZIP SHA256 `a23e8df66e45be602091b6c829b102d834148b1b18c40c2aee8488544ddf359e`. It verified all 19 inventoried files and returned `failure-evidence-only`, with both compiler completeness and mathematical acceptance false. That historical failure path deliberately does not compare its older source bytes to today's checkout.

At this source-review stage, the complete passing path has not yet been exercised on a passing contribution packet. That later verification must retain its own run/source/archive-bound report. This record does not assert a passing build or promote any blueprint status.

Imported dependency bytes are not packaged: their recorded hashes and provenance are checked for consistency, not authenticated by rerunning their compilation. Freshness is limited to the seven implementation roots and Audit, with no whole-project claim. Mathematical original-contract review, the exact inherited selected-family prerequisite, and final acceptance remain separate from this reader's compiler/audit consistency verdict.
