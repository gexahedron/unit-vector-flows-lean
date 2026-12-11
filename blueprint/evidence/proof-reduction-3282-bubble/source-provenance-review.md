# Independent provenance review of the generic bubble donors

**Verdict: PASS for exact source compatibility with the existing accepted fixed-continuation extraction.** This is a provenance review, separate from the independent mathematical review of the proposed homotopy deduction. It does not claim a new compiler run or a newly compiled varying-family theorem.

## Acceptance is bound to the exact source

I read the existing mainline receipt `blueprint/evidence/actual-continuation-bubble-extraction.json` at integration commit `2318f514a0823056f2ff2236edfb399312cc62ab`. It explicitly records `continuation-maps--bubble-extraction` as Proved, identifies verified source commit `8ba477c69b4a9a16a9911f3aa651f0b89b4c01d8`, and records strict warning-as-error builds using exact-source verified dependency artifacts. It states that independent replays reproduced the final compact and moving output hashes; it does not assert a whole-repository clean build.

The moving-family acceptance is the theorem `retained_cylindrical_original_all_site_extraction` in `CylindricalBubbleAllSitePaper.lean`. I independently verified its source SHA-256 `02f009628385a11fe7ab369617a6e4da0b52879e73797e8dbffab43ba131e437` against the accepted Git commit and the integration commit. Its recorded output SHA-256 is `b1a3dcb8d0484e4f6ec9be05543a6234f4dfa568666f85116b48817badeec524`. The source contains the exact theorem and its guarded recursive axiom report containing only `propext`, `Classical.choice` and `Quot.sound`.

I also checked all ten compact-family declaration entries in the same receipt: their source files match both their recorded hashes and the accepted source commit. The current accepted action remains Proved, its complete-node digest matches the active source audit, the audit names this acceptance receipt, and all eleven accepted declaration paths and exact source lines match. This ties the donor provenance to an existing accepted action and exact source, not merely to the existence of an import.

## The seventeen additional donors belong to that accepted source

I independently reconstructed the moving root's project import closure from the Git blobs of `8ba477c69b4a9a16a9911f3aa651f0b89b4c01d8`, without using current worktree imports as a substitute. Its closure contains 2,694 project modules. I also compared every one of those 2,694 source blobs with the integration commit: the complete accepted project source closure is unchanged. All seventeen additional generic donors named by the bubble proposal are in this accepted-source closure and are byte-for-byte identical at the integration commit and in the current materialized source files. The companion JSON records each SHA-256, accepted Git blob, and an explicit import path from the accepted moving root.

These seventeen modules cover local graph rescaling and its plane/half-plane cases, source windows, signed mass bounds, frozen physical readout, confined sphere/disc removal, concentration and Hofer normalization, and the exact native-form preservation used in the limit. The provenance result establishes reuse of already accepted source ingredients. Their hypotheses and suitability for the actual homotopy family are evaluated in the separate mathematical review.

The Lean toolchain, Lake manifest and Lake configuration are also byte-for-byte identical to the accepted source. The TauCeti dependency remains pinned at `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. No dependency change is required by these donors.

## Verification boundary

The existing mainline acceptance receipt supplies the prior compiler and replay evidence. I checked its exact source and active audit bindings, and I independently checked every donor against the accepted source tree. I did not obtain or rehash the historical compiled binaries, rerun Lean, or promote the proposed homotopy wrapper to a compiled theorem. The seventeen generic donors are verified source-compatible inputs to the mathematical deduction; the proposed 41-to-40 retirement remains contingent on that separate original-contract review and the final integration checks.
