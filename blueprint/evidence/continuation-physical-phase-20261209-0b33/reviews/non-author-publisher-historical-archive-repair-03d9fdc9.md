# Independent review of the exact historical-archive preservation repair

Date: 2026-12-10 UTC. Reviewer: `/root/publisher_final_review`, non-author of this publisher repair.

## Decision

**GO for the exact bounded source/docs repair at 03d9fdc915217255ec3c81525eafebb945fe2819.** It corrects the observed failure by preserving one already pinned historical archive as opaque data. It neither changes mathematical acceptance nor relaxes validation for any other payload. Final activation requires the separately refreshed immutable acceptance packet/configuration and current-main compatibility; this source review alone does not activate the controller.

Candidate tree: ee4b7af3673e56a99cdee4cbf8941d35e826f30f. Sole parent: f041ca2235ca57922295bf0c26579fb661fe9739. I independently fetched the commit and both modified files; the complete delta changes only the publisher script and its documentation. The inert repair branch is distinct from the live controller branch.

| Object | Git blob | UTF-8 bytes | SHA256 |
| --- | --- | ---: | --- |
| tools/lean/continuation_phase_publish_0b33.py | a2e7cfe1e4def3b2edbc37ef988adb5cdbd8f994 | 45683 | 814767f4957cb1771514c2f4940a3c8058baf4a65c2cb34f115660659fd15788 |
| docs/validation/continuation-phase-publication-controller-0b33.md | eb1e56abfd411bebd699696e68128f7bb219d2a9 | 9553 | 1068e382208c3876d6ef19766417202f276ea7c87b5e6ef62eee9443cfc07b2c |

## Actual failure and exact input

I independently fetched and read the complete terminal log of job148858854977 from run48460354794, attempt1, sourcef041. It is 18,968 UTF-8 bytes, SHA256 2ee56448256689a9b9a398e5f24b6de34c016d8629090a82b31b030769a00e0b. The controller reached old line643, then failed on the combined no-NUL/Git-blob guard. Metadata overlay, actual blueprint build, candidate commit and feature push occur later in the source and were not reached. The original guard's message did not identify the path or distinguish its two conditions.

The pinned complete undated evidence tree b63f43e8be19c41869733ba0afb182875f0c4a82 contains the historical file:

`blueprint/evidence/continuation-physical-phase-0b33/local-early-passes/evidence.tar.gz`

I independently fetched this file at primary22ae using base64 encoding, removed only the 2,588 transport LF separators, then performed strict canonical decode/re-encode. The decoded file is exactly 116,442 bytes, SHA256 fbd5197e7e3d84dde1aa12bc781453f661051845f2ecbaab9aa0aa8ffe8d15e7, with returned Git blob 7cfa910b29557f7d20c02531d0ffd7fb053b6a0b. It has 434 NUL bytes, first at offset22, and first-ten-byte hex 1f8b08082e3d196b02ff. The tree entry is regular mode100644. I did not extract, execute or normalize these raw bytes. This proves that the old no-NUL guard rejects this exact original payload even if its Git identity is correct.

The actual runner was Ubuntu24.04 with lfs:false and sparse checkout disabled. I checked the relevant current-main root/blueprint/evidence ancestors and the complete undated subtree: none contains a .gitattributes or .lfsconfig entry. The log contains no observed autocrlf or smudge/filter setting. No checkout-conversion theory is needed to explain the confirmed NUL refusal. The failed diagnostic ZIP was reported uploaded, but I did not inspect its contents or use its digest to infer them.

## Exact code-delta review

The new HISTORICAL_ARCHIVES dictionary has exactly one full literal repository path. Its immutable pin requires mode100644, Git blob7cfa910b29557f7d20c02531d0ffd7fb053b6a0b, size116442 and SHA256fbd5197e7e3d84dde1aa12bc781453f661051845f2ecbaab9aa0aa8ffe8d15e7. All four values match the independently observed original file. A new presence check requires that exact path in the already bounded payload.

The loop still rejects nonregular entries before reading. It now always verifies `git_blob(body) == row["blob"]` first, independently of NUL handling. Only the exact dictionary path then receives the additional fixed mode/blob/length/SHA256 check. After those checks, `continue` skips text decoding for this one opaque historical file. It introduces no extension wildcard, directory exemption, prefix match, user-configured allowlist, extraction or executable operation.

For every other payload the no-NUL test remains mandatory. Both raw producer-log segments retain their exact path/blob/size/SHA256 pins and strict ASCII base64-mirror equality; they remain subject to no-NUL validation and bypass only UTF-8 decoding. Every other file still must decode as UTF-8. The two raw-segment paths and the historical-archive path are distinct. Failure messages now distinguish a mismatched Git blob, the pinned archive mismatch and NUL text/log content, and include the path.

All source inventory checks, exact accepted evidence and proposal bindings, graft destinations, metadata restrictions, original-condition mapping, original machine-report boundaries, actual builder, complete final-tree comparisons, main/landing ref guards, sole-main-parent check and ordinary non-force push remain unchanged. Later complete-tree checks still require the exact original graft entries and modes, including the archive's original Git blob.

I independently reversed precisely the new archive constant, its required-presence line, the revised payload-validation block and the two explanatory comment changes. The complete resulting source is byte-for-byte equal to the previously reviewed publisher at f041/f36, SHA256 d2ccea3146c8a6798f5d3b7b430c6ba71934a3313ac856bc3e5bc4df80260470. No other runtime code was changed.

## Documentation and acceptance scope

I read the entire corrected documentation. It now records the actual failed execution and corrects the earlier inaccurate categorical statement that the complete graft contained no binary archive. It identifies the exact historical file and all its preservation pins. It explicitly keeps the archive inert: no extraction, execution, compiler-output loading, cache installation or promotion beyond its existing two-local-source diagnostic qualification. The documentation retains the separate actual-builder and final-candidate review requirements and gives the new exact script hash.

This is preservation of original historical bytes, not admission of those bytes as current proof evidence. The final mathematical and artifact acceptance continues to rest on the independently accepted e781 producer/b47 verifier records and complete actual audit bindings. No proof source, literal proposal, original action, original prerequisite, selected family, weight, radius, gauge, source space or manuscript statement changes in this repair. No Lean or original verifier rerun is called for or performed by it.

Main has advanced after the first activation to d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231. That new-main compatibility and the refreshed acceptance/configuration are a separate concrete review. The original failed-run evidence and all prior acceptance records should remain preserved; this review does not rewrite their historical conclusions.

## Verification boundaries

Performed: complete failed-log reading; complete relevant Git-tree inventory and attribute-path inspection; independent raw archive byte/hash/NUL confirmation without extraction; exact source and documentation hashing; complete diff reading; and exact reverse-patch restoration of the prior whole source.

Not performed: Python execution or syntax testing of the corrected source, archive extraction, Lean/cache/verifier execution, actual publisher retry, current-main compatibility acceptance for the new main, a ref update or a candidate merge. The first source really executed to its payload guard; that is not a claim that this corrected source has already executed.

The exact bounded source is suitable for the refreshed activation/configuration review. Its actual next hosted execution and generated candidate must still be reviewed before merge.
