# Independent review of the recovered evidence validator

Reviewer: `/root/cache_setup`, 2026-12-08. This review concerns the verifier implementation, not acceptance of the mathematical contribution.

Reviewed `validate_evidence.py` SHA-256:
`b015e2fdf091917c32644f3ea112f977c582f79aa3842ba646b3ad52feec712a`.

## Decision

I found no acceptance-weakening defect in the reviewed implementation. Its checks are consistent with the unchanged common build driver, compiler admission wrapper, scoped exporter, and exhaustive Lean origin audit. It is suitable for the independent reviewer's evaluation of a completed successful PR124 packet. This conclusion does not claim that PR124 has passed: the authentic packet available for this review is failed run 48174366107, and the verifier correctly rejects it.

The positive acceptance path still requires a genuine successful exact-source packet. The validator's mathematical-contract limitation is necessary: executable compiler and axiom evidence cannot replace review that the proved statements satisfy the original paper-facing action.

## Authentic packet used

I independently fetched the official run, jobs, artifact, PR and Git commit APIs and decoded job log for scoped run [48174366107](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48174366107), attempt 1, job 147860339362. Artifact 16225285285 has official ZIP SHA-256 `18c08876b5bfee8bddaa02753f3ed4364dfa2d458c6b8ddebce4e8b515a6c12f`; the downloaded ZIP has that exact digest. Its inner evidence archive SHA-256 is `4de508ece9eba6fdb2b7b30b3fdf50dedd911f22eeed9bf258e828f05f0dfd2c`.

The packet binds source head `edb9b55027e4efe829962f9b9860fa31cb00df36` to tested integration `d16d8499a624ab524ff3f7d5ec09a07fb2f7526b`, whose actual first parent is `c920366c05d0904ac995f808b89d850b30dac08b`. I verified all 21 inventory files and independently matched all 18 exported source/configuration/control files to both source and integration trees using official GitHub tree records, reconstructed Git tree hashes, and the exported blob bytes. The common `ci.py`, `lean_gate.py`, and `test_ci.py` blobs agree with the checked base.

I then exercised the recovered validator without changing its code or the authentic evidence:

- Its `read_packet` routine accepted the authentic transport, archive and per-member hashes and returned the expected failed build status with no strict results.
- Its `verify_build` routine rejected that packet with `Fresh strict evidence is incomplete`.
- Its full CLI exited 1, saved `accepted: false`, and reported `Workflow has not completed successfully`.

These are negative and transport checks. They do not simulate a successful proof or manufacture compiler receipts.

## Source and execution binding

The verifier requires independently obtained official metadata and an independently designated mathematical source SHA. It binds repository, branch, PR number, workflow path/name/ID, run attempt, source SHA, completed job, and every required job step. It obtains the tested integration and actual base from the official checked-base log line, then checks the two integration parents against Git objects and the API response.

The distinction between event base and actual integration base is handled correctly. The validator checks ancestry instead of requiring equality. This matters for run5, whose event base remains `c920366c` while its provisional integration has first parent `b8537257` after concurrent main advances. Final run5 acceptance must use its own completed log and exact integration receipt.

The source/configuration/control inventory is exact. Every exported byte is compared to both immutable source and integration revisions and to the review checkout. Pinned previously reviewed build-driver, admission-wrapper, exporter, workflow, compiler configuration and Audit bytes cannot be silently replaced by producer-supplied digests. Evidence-only delivery commits are permitted, while other unexecuted changes are rejected.

The original action snapshot is compared to the immutable original claim commit and the actual blueprint entry. Thus neither a shortened action nor relaxed hypotheses can pass solely by retaining the action identifier.

## Archive, private outputs and dependency receipts

The archive reader rejects duplicate JSON keys, nonfinite JSON constants, duplicate archive names, noncanonical/traversing paths, linked or nonregular tar members, encrypted/linked ZIP members and inventory discrepancies. It checks the original GitHub ZIP digest and size, exact three-file ZIP layout, inner archive checksum, byte-identical inner/outer manifests and every member's digest and size. It streams fresh compiled outputs while retaining their authenticated metadata, avoiding unnecessary memory copies.

The strict-review routine requires all ten exact roots, each passed with exit code zero, stable input hashes, source hash and pinned compiler hash. It checks the actual command shape and flags, the reviewed wrapper invocation, private run namespace, chronological invocations and the complete fresh-driver log. It reconciles the plan with the checked-base Git diff and the exact implementation-plus-audit manifest.

For every root it requires `.olean`, `.ilean`, `.olean.private` and `.olean.server`; additional native companions must remain under the owned basename and agree with the complete tar inventory. Their hashes, nonzero lengths and write timestamps are checked. Owned imports must come from earlier freshly compiled roots with matching companion hashes. Project imports outside the fresh namespace, inherited owned artifacts, unstable borrowed hashes and missing direct owned dependencies are rejected.

I compared these rules directly with the pinned common driver's `fresh_project_namespace`, `dependency_artifacts` and `_strict_check_seeded` routines. I also checked a genuine successful prerequisite packet from run 48146402132: its Lean 4.36 compiler commands and emitted `.olean`, `.ilean`, private/server and IR companions agree with the shapes being required here. That prerequisite packet is not substituted for this contribution's required fresh execution.

## Exhaustive origin and axiom audit

The verifier independently enumerates the 44 required public heads and their expected origin/kind across the nine implementation modules. It checks every actual audit row, unique declaration names, private/public flags, origin counts and aggregate totals. Recursive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

Exhaustiveness rests on the pinned Lean Audit implementation and its fresh successful execution, not on trusting a summary count alone. I reviewed that code: it imports all nine origins publicly and with `import all`, enumerates actual originating constants through module indices in the nonexporting environment, checks required heads in the exporting environment, and collects recursive axioms for every enumerated declaration, including private and generated declarations. The recovered verifier checks the resulting complete rows and totals against that execution.

## Limits and next step

No local proof rebuild was performed. Borrowed dependency bodies remain absent by design; their input inventories, stable hashes, fresh owned-import links and unchanged hosted-driver semantics provide the recorded provenance. All ten owned roots and the complete origin audit must still be freshly compiled in the authoritative successful scoped run.

This review covers the validator bytes identified above and the genuine failed-run probes. If validator code changes, the independent reviewer should record its new hash and review the delta before applying it to final evidence.

## Follow-up regression test review

After the initial review, I read and executed the completed `test_validator.py`, SHA-256 `8745b3bfd66befbe232a376fceb68d3d50aa5d6bc4220e2c0a8ca716e354cf28`. All 27 tests passed. The validator itself remained at the same reviewed hash. The tests exercise complete synthetic record shapes and rejection of missing private companions, stale owned imports, inherited owned outputs, substituted hashes, failed exits, unstable inputs, duplicate roots, axiom/private/public audit discrepancies, path aliases, duplicate JSON keys, altered integration parents, invalid event-base ancestry, altered original actions and changed pinned controls.

The fixtures are explicitly synthetic and are used only inside checker unit tests. They import no producer build code, run no Lean compiler and publish no mathematical acceptance report. Their passing result is evidence about the checker, alongside the authentic failed-packet checks above; it grants no proof acceptance. README prose was not part of this executable review.
