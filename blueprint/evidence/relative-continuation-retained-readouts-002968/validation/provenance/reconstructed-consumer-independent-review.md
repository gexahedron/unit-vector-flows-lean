# Independent review of the reconstructed focused-evidence consumer

Reviewer: /root/claims_audit, session 00296802fa1d. Date: 2026-12-07.

## Exact reviewed identities

- Consumer: review_focused_reconstructed.py, SHA256 80e9ec6cca0fcc1c0107d4a610e0642233682ca783618fd0981aedf324c48b14.
- Third-run frozen expectation: SHA256 55c5a992aae0581ed6355cdd07e1481d8b8603da54d986e8c65b0e1efb3f2bab.
- Diagnostic source: e32d736400572813916f868c33f96934c3c654a7.
- Diagnostic helper: 5af24f0ef15dff5aa3255a6847c2ea3995538cfe.
- Diagnostic run/attempt: 47903869491 / 1; artifact 16099456987.
- Actual executed workflow merge: b06b1accb8be0d4a7f899e4dd4b75c19e7e2e9ab.
- Outer diagnostic ZIP: 37,366,681 bytes; SHA256 338bb0749f21daf6dbdd754bbaca13475c3feff653fa3df8c8e868916e904b22.
- Byte-pinned pure audit parser: SHA256 619f42206ea4aed36627deaebf4fcfafb1fa45038d1141f8c7be5704e0f99b60.

This is a review of a newly reconstructed consumer, not an assertion that its code has the lost verifier's byte identity. The reviewer saved and inspected an immutable local snapshot of the stated consumer hash. No Lean compiler or producer scheduler was executed during this review.

## Verdict

No acceptance-blocking defect was found for the specified third-run diagnostic packet or for the corresponding full-five-success acceptance packet using this same consumer logic and a separately reviewed, source-bound frozen expectation. The consumer's trust boundary includes the independently authenticated immutable-source recovery inputs. A consumer pass alone does not establish those inputs' provenance.

The current diagnostic run has no acceptance candidate. Its four successful implementation checks remain diagnostic progress. The corrected audit and all four implementation roots must satisfy the selected all-five-fresh-in-one-run acceptance schema in the subsequent run. The previously considered two-run continuation scheme is not being used.

## Evidence and fail-closed behavior inspected

The archive stage verifies the independently pinned complete ZIP digest and size, rejects duplicate names, unsafe paths, links and nonregular entries, and requires exact ZIP/manifest membership. Every member's size and SHA256 are checked. The manifest binds the source, compiler, run/attempt and actual workflow identity.

The provider stage binds the live GitHub run, repository, reviewed helper commit, pull request, artifact identity/digest, executed merge and its helper parent. It preserves the discrepancy between the run's recorded base and actual executed base and checks their authenticated ancestry, rather than replacing the actual executed merge by a later PR mergeability result.

All fifteen packaged helper controls are byte-pinned. The owned sources, three root configuration files and contribution manifest are matched to frozen immutable Git contents. The complete source/header graph, effective import edges, compiler/parser identity and fixed closure counts are checked. The reconstructed recursive source certificate includes each module's source bytes, configuration, package options and ordered import digests.

For all 2,226 project prerequisites, the consumer verifies original raw receipts/logs, the authenticated original eight-file inventory rows, direct source/import snapshots, exact compiler recipes and any embedded memory-retry envelopes. The 31 inherited recursive certificates are recomputed. The 8,290 external rows remain the explicitly retained official-cache foundation; the consumer checks their complete inventories and source/configuration/bootstrap provenance. It does not claim to have rerun those external proofs.

The original PR77 provider, outer/inner archive pins, original inventory, export identity and retained cache marker remain explicitly bound. Before/after prerequisite reports must be byte-identical. The bootstrap planner's raw JSON digest is reconstructed with the original DFS and field insertion order from the independently frozen graph; the mismatch caused by later sorted-key serialization was not resolved by dropping the graph check.

Each reached owned invocation must have the exact strict command, original owned memory recipe, current run/attempt/workflow identity, ordered freshness timestamps, unmodified direct snapshots, a valid full recursive source certificate, matching raw log and actual exported output bytes. A passed owned root must have all six outputs. Current-run project compiler receipts outside the five owned modules are rejected. Raw console order and bounded collector summaries are cross-checked.

Missing candidate state remains acceptance=false. Acceptance requires all five roots to have passed, a successful provider run, exact candidate source/run/receipt bindings, all 36 forced source-replay rows, and the exhaustive actual-origin/public-head/standard-three-axiom audit. The byte-pinned parser was inspected: it performs pure JSON/schema/visibility/count/axiom validation and has no compiler or workspace side effects.

## Independent expectation checks performed

The reviewer independently fetched all fifteen third-helper files at immutable helper 5af24f0e and matched their UTF-8 SHA256 hashes to the expectation. The five owned E32 source files, three root configuration files and contribution manifest were independently fetched and matched as well. All frozen sidecar digests match, and the 43 historical M10000 recipes match the reviewed unchanged builder.

The diagnostic artifact/run identity, digest and actual executed workflow were independently observed through GitHub. The actual workflow bytes were fetched at b06b1acc, with SHA256 3b8546059e1161fb67dc0c8c2b959a17c296686e6407e3a2f8eb15d146a80ede; its parents are main 5de3a3224d55e95f006f845932ca766120d21612 and reviewed helper 5af24f0e. The workflow pins E32 exactly.

The complete immutable-source/configuration/header recovery is recorded separately in expectation-recovery-report.json. Its canonical original project source/raw-receipt projection remains 9b4f8b8bea2e4584cd744185fe1ffd6d54afae681101aaa15a3ee44f416ad790. The moving-readout import-all insertion adds only StationarySphereFrameNorm, already among those prerequisites. This review does not relabel reconstructed recovery files as lost original bytes.

## Subsequent-run binding

For the subsequent run, freeze and independently review the new proof/helper/run/attempt/artifact identities, actual executed merge and raw workflow bytes. Preserve the same source/configuration/header and receipt gates. The two corrected audit kinds are the only Lean source changes after E32; no implementation proof bytes change.

The final helper's single concurrency boolean change is scheduling only. It preserves the unique session/PR concurrency group and all proof/check logic. It must nevertheless be recorded as a new workflow byte identity. No acceptance follows from a queued or running job, a diagnostic-only packet, or a green badge without the required complete evidence review.

This review gives no blueprint status promotion. The original unsplit continuation-analysis--parameter-sections action remains Open with the previously recorded narrower mathematical scope.
